import SquareIce.Probability.RealTimeSecondMomentResidue

/-!
# Physical rate-two jump bracket and its Lebesgue occupation

The conditional second moment of one completed continuous Dynkin innovation is
also the outgoing second moment of the actual corrected jump. The skeleton
centering and the rate-two holding variance combine to remove the compensator;
they do not remove a term from the physical jump second moment.

We use this to define the literal rate-two physical bracket density. Its time
integral is a genuine Bochner/Lebesgue occupation integral on an arbitrary
`JumpClock`. The exact occupation formula contains completed holding times and
an unfinished current interval. At a completed arrival it differs from the
arrival-index bracket by an explicit centered-holding defect. No erasure of
that defect, fixed-real-time martingale, `thm:main`, or `qip` is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalOccupationBracket

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2

/-- Complex variance about a constant mean, in the form needed by the physical
jump bracket. The finite outgoing type makes every displayed function
integrable; no boundedness hypothesis is hidden in the statement. -/
lemma integral_normSq_sub_mean_add_normSq_mean
    (ν : Measure Choice) [IsProbabilityMeasure ν] (A : Choice → ℂ) (m : ℂ)
    (hm : (∫ c, A c ∂ν) = m) :
    (∫ c, Complex.normSq (A c - m) ∂ν) + Complex.normSq m =
      ∫ c, Complex.normSq (A c) ∂ν := by
  let J : Choice → ℂ := fun c => A c - m
  have hA : Integrable A ν := Integrable.of_finite
  have hJ : Integrable J ν := hA.sub (integrable_const m)
  have hnormJ : Integrable (fun c => Complex.normSq (J c)) ν := Integrable.of_finite
  have hnormA : Integrable (fun c => Complex.normSq (A c)) ν := Integrable.of_finite
  have hcross : Integrable (fun c => 2 * (J c * conj m).re) ν := Integrable.of_finite
  have hpoint (c : Choice) :
      Complex.normSq (A c) = Complex.normSq (J c) + Complex.normSq m +
        2 * (J c * conj m).re := by
    rw [show A c = J c + m by simp [J], Complex.normSq_add]
  have hJM : Integrable (fun c => J c * conj m) ν := hJ.mul_const _
  have hJMint : (∫ c, J c * conj m ∂ν) = 0 := by
    rw [integral_mul_const, show (∫ c, J c ∂ν) = 0 by
      rw [show (∫ c, J c ∂ν) = (∫ c, A c ∂ν) - m by
        rw [integral_sub hA (integrable_const m), integral_const,
          probReal_univ, one_smul], hm, sub_self], zero_mul]
  have hJMre : (∫ c, (J c * conj m).re ∂ν) = 0 := by
    calc
      _ = (∫ c, J c * conj m ∂ν).re := integral_re (𝕜 := ℂ) hJM
      _ = 0 := by rw [hJMint]; rfl
  have hsplit : (∫ c, Complex.normSq (A c) ∂ν) =
      (∫ c, Complex.normSq (J c) ∂ν) + Complex.normSq m +
        ∫ c, 2 * (J c * conj m).re ∂ν := by
    calc
      _ = ∫ c, (Complex.normSq (J c) + Complex.normSq m +
          2 * (J c * conj m).re) ∂ν := integral_congr_ae (ae_of_all _ hpoint)
      _ = (∫ c, Complex.normSq (J c) + Complex.normSq m ∂ν) +
          ∫ c, 2 * (J c * conj m).re ∂ν :=
        integral_add (μ := ν) (f := fun c => Complex.normSq (J c) + Complex.normSq m)
          (g := fun c => 2 * (J c * conj m).re)
          (hnormJ.add (integrable_const _)) hcross
      _ = _ := by
        rw [integral_add (μ := ν) (f := fun c => Complex.normSq (J c))
          (g := fun _ => Complex.normSq m) hnormJ (integrable_const _), integral_const,
          probReal_univ, one_smul]
  rw [hsplit, integral_const_mul, hJMre]
  ring

/-- Second moment of a centered outgoing jump plus an independent centered
rate-two holding-time multiple. This is the product-kernel calculation behind
both the initial and the successor physical normalization. -/
lemma integral_normSq_add_rateTwoCenteredValue
    (ν : Measure Choice) [IsProbabilityMeasure ν] (J : Choice → ℂ) (d : ℂ) :
    (∫ y, Complex.normSq (J y.2 + rateTwoCenteredValue y.1 * d)
      ∂(expMeasure (2 : ℝ)).prod ν) =
    (∫ c, Complex.normSq (J c) ∂ν) + (1 / 4 : ℝ) * Complex.normSq d := by
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  have hJ_complex : Integrable (fun z : ℝ × Choice => J z.2) (μ.prod ν) :=
    (Integrable.of_finite : Integrable J ν).comp_snd μ
  have hJ : Integrable (fun z : ℝ × Choice => Complex.normSq (J z.2)) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => Complex.normSq (J c)) ν).comp_snd μ
  have hH : Integrable (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1))
      (μ.prod ν) := integrable_normSq_rateTwoCenteredValue.comp_fst ν
  have hHd : Integrable (fun z : ℝ × Choice =>
      Complex.normSq (rateTwoCenteredValue z.1 * d)) (μ.prod ν) := by
    have heq : (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1 * d)) =
        fun z => Complex.normSq (rateTwoCenteredValue z.1) * Complex.normSq d := by
      funext z
      exact Complex.normSq_mul _ _
    rw [heq]
    exact hH.mul_const _
  have hQ : Integrable (fun z : ℝ × Choice =>
      rateTwoCenteredValue z.1 * (J z.2 * conj d)) (μ.prod ν) := by
    have hl : Integrable rateTwoCenteredValue μ := integrable_rateTwoCenteredValue
    have hr : Integrable (fun c => J c * conj d) ν :=
      (Integrable.of_finite : Integrable J ν).mul_const _
    exact hl.mul_prod hr
  have hQ_integral : (∫ z : ℝ × Choice,
      rateTwoCenteredValue z.1 * (J z.2 * conj d) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (J c * conj d) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => J c * conj d)
      _ = 0 := by rw [show (∫ r, rateTwoCenteredValue r ∂μ) = 0 from
        integral_rateTwoCenteredValue, zero_mul]
  have hcross_pointwise (z : ℝ × Choice) :
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re =
        2 * (rateTwoCenteredValue z.1 * (J z.2 * conj d)).re := by
    apply congrArg (fun w : ℂ => 2 * w.re)
    simp only [map_mul, rateTwoCenteredValue, Complex.conj_ofReal]
    ring
  have hcross_int : Integrable (fun z : ℝ × Choice =>
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re) (μ.prod ν) := by
    apply (hQ.re.const_mul 2).congr
    exact ae_of_all _ (fun z => (hcross_pointwise z).symm)
  have hcross : (∫ z : ℝ × Choice,
      2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν) = 0 := by
    calc
      _ = 2 * ∫ z : ℝ × Choice,
          (rateTwoCenteredValue z.1 * (J z.2 * conj d)).re ∂μ.prod ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hcross_pointwise)
      _ = 2 * (∫ z : ℝ × Choice,
          (rateTwoCenteredValue z.1 * (J z.2 * conj d)) ∂μ.prod ν).re := by
        have hre := integral_re (𝕜 := ℂ) hQ
        simpa only [RCLike.re_to_complex] using congrArg (fun x : ℝ => 2 * x) hre
      _ = 0 := by rw [hQ_integral]; simp
  simp only [μ] at *
  simp_rw [Complex.normSq_add]
  have hsplit : (∫ z : ℝ × Choice,
      Complex.normSq (J z.2) + Complex.normSq (rateTwoCenteredValue z.1 * d) +
        2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν) =
      (∫ z : ℝ × Choice, Complex.normSq (J z.2) +
        Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν) +
      ∫ z : ℝ × Choice,
        2 * (J z.2 * conj (rateTwoCenteredValue z.1 * d)).re ∂μ.prod ν :=
    integral_add (hJ.add hHd) hcross_int
  rw [hsplit]
  have hsum : (∫ z : ℝ × Choice, Complex.normSq (J z.2) +
      Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν) =
      (∫ z : ℝ × Choice, Complex.normSq (J z.2) ∂μ.prod ν) +
      ∫ z : ℝ × Choice, Complex.normSq (rateTwoCenteredValue z.1 * d) ∂μ.prod ν :=
    integral_add hJ hHd
  rw [hsum]
  have hHd_integral : (∫ z : ℝ × Choice, Complex.normSq (rateTwoCenteredValue z.1 * d)
      ∂μ.prod ν) = (1 / 4 : ℝ) * Complex.normSq d := by
    have heq : (fun z : ℝ × Choice => Complex.normSq (rateTwoCenteredValue z.1 * d)) =
        fun z => Complex.normSq (rateTwoCenteredValue z.1) * Complex.normSq d := by
      funext z
      exact Complex.normSq_mul _ _
    rw [heq]
    calc
      _ = (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ) *
          ∫ _c : Choice, Complex.normSq d ∂ν :=
        integral_prod_mul (fun r => Complex.normSq (rateTwoCenteredValue r))
          (fun _ => Complex.normSq d)
      _ = (1 / 4 : ℝ) * Complex.normSq d := by
        rw [show (∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ) = 1 / 4 from
          integral_normSq_rateTwoCenteredValue, integral_const, probReal_univ, one_smul]
  rw [hHd_integral, hcross, add_zero]
  have hJ_integral : (∫ z : ℝ × Choice, Complex.normSq (J z.2) ∂μ.prod ν) =
      ∫ c, Complex.normSq (J c) ∂ν := by
    calc
      _ = μ.real Set.univ • ∫ c, Complex.normSq (J c) ∂ν :=
        integral_fun_snd (fun c => Complex.normSq (J c))
      _ = _ := by rw [probReal_univ, one_smul]
  rw [hJ_integral]

/-- The actual corrected jump before the continuous-time compensator. -/
def nextPhysicalCorrectedJump (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : ↥(Finset.Iic a)) → Choice)
    (c : Choice) : ℂ :=
  latticeCoordinate i (spatialJump c) + nextObservableSummand F ω start h c -
    F.toFun (translate (prefixState start h) ω)

/-- The previous skeleton-centered increment is the physical jump minus half
of the continuous drift. -/
lemma nextCorrectedIncrement_eq_physical_sub_drift
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (h : (j : ↥(Finset.Iic a)) → Choice) (c : Choice) :
    nextCorrectedIncrement i F ω start h c =
      nextPhysicalCorrectedJump i F ω start h c -
        continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1) / 2 := by
  rfl

/-- The outgoing second moment of the actual corrected jump. -/
noncomputable def nextPhysicalJumpSecondMoment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (h : (j : ↥(Finset.Iic a)) → Choice) : ℝ :=
  ∫ c, Complex.normSq (nextPhysicalCorrectedJump i F ω start h c)
    ∂nextChoiceKernel ω start a h

/-- **Completed-arrival energy is physical jump energy.** The `1/4` variance
of a rate-two exponential holding time exactly restores the square of the
half-drift subtracted from the centered skeleton increment. -/
theorem completedJumpNextSecondMoment_eq_physical
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    completedJumpNextSecondMoment i F ω start p =
      nextPhysicalJumpSecondMoment i F ω start p.2 := by
  let A : Choice → ℂ := nextPhysicalCorrectedJump i F ω start p.2
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  have hmean : (∫ c, A c ∂nextChoiceKernel ω start a p.2) = d / 2 := by
    have hz := integral_nextCorrectedIncrement i F ω start p.2
    simp_rw [nextCorrectedIncrement_eq_physical_sub_drift] at hz
    change (∫ c, (A c - d / 2) ∂nextChoiceKernel ω start a p.2) = 0 at hz
    rw [integral_sub (Integrable.of_finite : Integrable A _)
      (integrable_const (d / 2)), integral_const, probReal_univ, one_smul] at hz
    exact sub_eq_zero.mp hz
  have hv := integral_normSq_sub_mean_add_normSq_mean
    (nextChoiceKernel ω start a p.2) A (d / 2) hmean
  change (∫ c, Complex.normSq (nextCorrectedIncrement i F ω start p.2 c)
      ∂nextChoiceKernel ω start a p.2) + (1 / 4 : ℝ) * Complex.normSq d = _
  simp_rw [nextCorrectedIncrement_eq_physical_sub_drift]
  change (∫ c, Complex.normSq (A c - d / 2) ∂nextChoiceKernel ω start a p.2) +
    (1 / 4 : ℝ) * Complex.normSq d = ∫ c, Complex.normSq (A c) ∂_
  have hnorm : Complex.normSq (d / 2) = (1 / 4 : ℝ) * Complex.normSq d := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_div]
    norm_num
    ring
  rw [← hnorm]
  exact hv

/-- The actual first corrected jump, before either skeleton or holding-time
compensation. -/
def initialPhysicalCorrectedJump (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (c : Choice) : ℂ :=
  latticeCoordinate i (spatialJump c) +
    F.toFun (translate (start + spatialJump c) ω) - F.toFun (translate start ω)

lemma initialCorrectedChoiceIncrement_eq_physical_sub_drift
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (c : Choice) :
    initialCorrectedChoiceIncrement i F ω start c =
      initialPhysicalCorrectedJump i F ω start c -
        (drift i (translate start ω) +
          complexEnvironmentGenerator F.toFun (translate start ω)) / 2 := by
  rfl

/-- The deterministic initial environment's outgoing physical jump energy. -/
noncomputable def initialPhysicalJumpSecondMoment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℝ :=
  ∫ c, Complex.normSq (initialPhysicalCorrectedJump i F ω start c)
    ∂(choicePMF ω start).toMeasure

/-- The first holding/first-choice pair has exactly the independent product
law needed by the physical second-moment calculation. -/
lemma hasLaw_initialHoldingChoice (ω : Environment) (start : Lattice) :
    HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0))
      ((expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  refine ⟨(measurable_pi_apply 0).comp measurable_fst |>.prodMk
    ((measurable_pi_apply 0).comp measurable_snd) |>.aemeasurable, ?_⟩
  change (dynkinRateTwoGapLaw.prod (skeletonLaw ω start)).map
    (Prod.map (fun T : ℕ → ℝ => T 0) (fun C : ℕ → Choice => C 0)) = _
  rw [← Measure.map_prod_map dynkinRateTwoGapLaw (skeletonLaw ω start)
    (measurable_pi_apply 0) (measurable_pi_apply 0),
    (hasLaw_dynkinRateTwoGapLaw_apply 0).map_eq, skeletonLaw_map_zero]

/-- Initial completed-arrival energy is also exactly physical jump energy;
there is no unmatched initial defect term. -/
theorem completedJumpInitialSecondMoment_eq_physical
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    completedJumpInitialSecondMoment i F ω start =
      initialPhysicalJumpSecondMoment i F ω start := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Q := (expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure
  let X := fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)
  let J := initialCorrectedChoiceIncrement i F ω start
  let A := initialPhysicalCorrectedJump i F ω start
  let d : ℂ := drift i (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let H : ℝ × Choice → ℝ := fun y =>
    Complex.normSq (J y.2 + rateTwoCenteredValue y.1 * d)
  have hHm : StronglyMeasurable H := by
    apply Complex.continuous_normSq.comp_stronglyMeasurable
    apply StronglyMeasurable.add
    · exact ((measurable_of_countable J).comp measurable_snd).stronglyMeasurable
    · exact (Complex.measurable_ofReal.comp
        (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
  have htransport := (hasLaw_initialHoldingChoice ω start).integral_comp
    (f := H) hHm.aestronglyMeasurable
  have hraw : (∫ z, Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 0)
      ∂P) = ∫ y, H y ∂Q := by
    calc
      _ = ∫ z, (H ∘ X) z ∂P := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [Function.comp_apply, H, X, J, d]
        rw [show rawContinuousDynkinInnovation z.1 i F ω start z.2 0 =
          initialCorrectedChoiceIncrement i F ω start (z.2 0) +
            rateTwoCenteredValue (z.1 0) * d by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, d]]
      _ = _ := by simpa only [P, Q, X] using htransport
  have hprod : (∫ y, H y ∂Q) =
      (∫ c, Complex.normSq (J c) ∂(choicePMF ω start).toMeasure) +
        (1 / 4 : ℝ) * Complex.normSq d :=
    integral_normSq_add_rateTwoCenteredValue (choicePMF ω start).toMeasure J d
  have hmean : (∫ c, A c ∂(choicePMF ω start).toMeasure) = d / 2 := by
    have hz := integral_initialCorrectedChoiceIncrement i F ω start
    change (∫ c, (A c - d / 2) ∂(choicePMF ω start).toMeasure) = 0 at hz
    rw [integral_sub (Integrable.of_finite : Integrable A _)
      (integrable_const (d / 2)), integral_const, probReal_univ, one_smul] at hz
    exact sub_eq_zero.mp hz
  have hv := integral_normSq_sub_mean_add_normSq_mean
    (choicePMF ω start).toMeasure A (d / 2) hmean
  have hnorm : Complex.normSq (d / 2) = (1 / 4 : ℝ) * Complex.normSq d := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_div]
    norm_num
    ring
  unfold completedJumpInitialSecondMoment initialPhysicalJumpSecondMoment
  rw [hraw, hprod]
  change (∫ c, Complex.normSq (A c - d / 2) ∂(choicePMF ω start).toMeasure) +
    (1 / 4 : ℝ) * Complex.normSq d = ∫ c, Complex.normSq (A c) ∂_
  rw [← hnorm]
  exact hv

/-- Physical instantaneous bracket density: outgoing corrected jump energy,
multiplied by the actual total outgoing clock rate two. -/
noncomputable def physicalJumpBracketDensity (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ →
      ((ℕ → ℝ) × (ℕ → Choice)) → ℝ
  | 0, _ => 2 * initialPhysicalJumpSecondMoment i F ω start
  | a + 1, z => 2 * nextPhysicalJumpSecondMoment i F ω start
      (completedJumpPrefix a z).2

/-- The physical density is exactly twice every old completed-arrival bracket
density, including the separately treated initial jump. -/
theorem physicalJumpBracketDensity_eq_two_completed
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    physicalJumpBracketDensity i F ω start k z =
      2 * completedJumpBracketDensity i F ω start k z := by
  cases k with
  | zero =>
      simp only [physicalJumpBracketDensity, completedJumpBracketDensity]
      rw [completedJumpInitialSecondMoment_eq_physical]
  | succ a =>
      simp only [physicalJumpBracketDensity, completedJumpBracketDensity]
      rw [completedJumpNextSecondMoment_eq_physical]

lemma nextPhysicalJumpSecondMoment_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} (h : (j : ↥(Finset.Iic a)) → Choice) :
    0 ≤ nextPhysicalJumpSecondMoment i F ω start h := by
  exact integral_nonneg fun _ => Complex.normSq_nonneg _

lemma initialPhysicalJumpSecondMoment_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    0 ≤ initialPhysicalJumpSecondMoment i F ω start := by
  exact integral_nonneg fun _ => Complex.normSq_nonneg _

lemma physicalJumpBracketDensity_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ physicalJumpBracketDensity i F ω start k z := by
  rw [physicalJumpBracketDensity_eq_two_completed]
  exact mul_nonneg (by norm_num) (completedJumpBracketDensity_nonneg i F ω start k z)

/-- Centered-holding difference between physical occupation and the
arrival-index bracket. It is deliberately not discarded. -/
noncomputable def completedHoldingBracketDefect (clock : JumpClock)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range n, 2 * (clock.holdingTime k - 1 / 2) *
    completedJumpBracketDensity i F ω start k z

lemma completedHoldingBracketDefect_zero (clock : JumpClock)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedHoldingBracketDefect clock i F ω start 0 z = 0 := by
  simp [completedHoldingBracketDefect]

/-- Exact occupied physical bracket through a completed arrival. The left side
is a true interval integral, not notation for an arrival sum. -/
theorem integral_physicalJumpBracketDensity_jumpTime
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) (n : ℕ) :
    (∫ u in (0 : ℝ)..clock.jumpTime n,
      physicalJumpBracketDensity i F ω start (clock.count u) z) =
    completedJumpCumulativeBracket i F ω start (n + 1) z +
      completedHoldingBracketDefect clock i F ω start (n + 1) z := by
  rw [clock.integral_subordinate_jumpTime
    (fun k => physicalJumpBracketDensity i F ω start k z) n]
  simp_rw [physicalJumpBracketDensity_eq_two_completed]
  unfold completedJumpCumulativeBracket completedHoldingBracketDefect
  simp only [smul_eq_mul]
  rw [Finset.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  ring

/-- Exact physical occupation at arbitrary time. The final term is the actual
unfinished holding interval at its own outgoing jump-energy density. -/
theorem integral_physicalJumpBracketDensity
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, physicalJumpBracketDensity i F ω start (clock.count u) z) =
    completedJumpCumulativeBracket i F ω start (clock.count t) z +
      completedHoldingBracketDefect clock i F ω start (clock.count t) z +
      (t - clock.holdingStart (clock.count t)) *
        physicalJumpBracketDensity i F ω start (clock.count t) z := by
  rw [clock.integral_subordinate (fun k => physicalJumpBracketDensity i F ω start k z) t]
  have hcompleted :
      (∑ k ∈ Finset.range (clock.count t), clock.holdingTime k •
        physicalJumpBracketDensity i F ω start k z) =
      completedJumpCumulativeBracket i F ω start (clock.count t) z +
        completedHoldingBracketDefect clock i F ω start (clock.count t) z := by
    simp_rw [physicalJumpBracketDensity_eq_two_completed]
    unfold completedJumpCumulativeBracket completedHoldingBracketDefect
    simp only [smul_eq_mul]
    rw [Finset.sum_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  rw [hcompleted]
  rfl

/-- On a good straddle the stopped cumulative bracket has its literal
`k+1`-arrival value. -/
lemma stoppedValue_completedJumpCumulativeBracket_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    stoppedValue (completedJumpCumulativeBracket i F ω start) (firstArrivalAfter s) z =
      completedJumpCumulativeBracket i F ω start (k + 1) z := by
  change completedJumpCumulativeBracket i F ω start
    ((firstArrivalAfter s z).untopA) z = _
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
  rfl

/-- **Physical fixed-time second-moment bridge on a good stratum.** The actual
next-arrival Lebesgue occupation is on the right. The centered-holding defect,
the terminal compensated square, and the original unfinished self/cross
residue all remain explicit. -/
theorem normSq_continuousCorrectedProcess_straddle_eq_physicalOccupation
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} (hk : z ∈ quenchedStraddle (s : ℝ) k) :
    Complex.normSq (continuousCorrectedProcess (goodJumpClock z.1 hg)
      i F ω start z.2 (s : ℝ)) =
    (∫ u in (0 : ℝ)..(goodJumpClock z.1 hg).jumpTime k,
      physicalJumpBracketDensity i F ω start ((goodJumpClock z.1 hg).count u) z) -
      completedHoldingBracketDefect (goodJumpClock z.1 hg) i F ω start (k + 1) z +
      completedJumpTerminalCompensatedSquare i F ω start (firstArrivalAfter (s : ℝ)) z +
      unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z) := by
  rw [integral_physicalJumpBracketDensity_jumpTime]
  have hX := continuousCorrectedProcess_eq_completedJump_add_unfinishedCorrection
    z hg i F ω start hk
  have hM := stoppedValue_completedJumpRawProcess_straddle z hg i F ω start hk
  have hK := stoppedValue_completedJumpCumulativeBracket_straddle z hg i F ω start hk
  have hR := realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hk
  rw [hR]
  rw [hX, hM]
  change Complex.normSq (completedJumpRawProcess i F ω start (k + 1) z +
    unfinishedStraddleCorrection i F ω start (s : ℝ) k z) = _
  unfold completedJumpTerminalCompensatedSquare completedJumpTerminalRawProcess
    completedJumpTerminalBracket unfinishedSecondMomentResidue
  rw [hM, hK, Complex.normSq_add]
  ring

/-- Real centered holding variable used in the occupation defect. -/
def centeredHoldingReal (r : ℝ) : ℝ := 2 * (r - 1 / 2)

lemma measurable_centeredHoldingReal : Measurable centeredHoldingReal := by
  exact measurable_const.mul (measurable_id.sub measurable_const)

lemma integrable_centeredHoldingReal : Integrable centeredHoldingReal (expMeasure (2 : ℝ)) := by
  exact (SquareIce.Probability.integrable_id_expMeasure_two.sub
    (integrable_const (1 / 2 : ℝ))).const_mul 2

lemma integral_centeredHoldingReal :
    (∫ r, centeredHoldingReal r ∂expMeasure (2 : ℝ)) = 0 := by
  unfold centeredHoldingReal
  rw [integral_const_mul]
  have h : (∫ r : ℝ, (r - 1 / 2) ∂expMeasure (2 : ℝ)) = 0 := by
    rw [integral_sub (μ := expMeasure (2 : ℝ)) (f := fun r : ℝ => r)
      (g := fun _ => (1 / 2 : ℝ)) SquareIce.Probability.integrable_id_expMeasure_two
      (integrable_const _), integral_const, probReal_univ, one_smul,
      SquareIce.Probability.integral_id_expMeasure_two]
    norm_num
  rw [h, mul_zero]

lemma integrable_abs_centeredHoldingReal :
    Integrable (fun r => |centeredHoldingReal r|) (expMeasure (2 : ℝ)) :=
  integrable_centeredHoldingReal.abs

/-- Exact conditional law of a holding-coordinate transform multiplied by the
next predictable physical energy, in the successor prefix filtration. -/
lemma condExp_nextHoldingTransform
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφi : Integrable φ (expMeasure (2 : ℝ)))
    (a : ℕ) :
    let P := dynkinQuenchedClockSkeletonLaw ω start
    P[fun z => φ (z.1 (a + 1)) * completedJumpNextSecondMoment i F ω start
        (completedJumpPrefix a z) |
      (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[P]
    fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) *
      ∫ r, φ r ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let X := completedJumpPrefix a
  let Y := completedJumpNext a
  let B : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice) → ℝ :=
    completedJumpNextSecondMoment i F ω start
  let H : (((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
      (ℝ × Choice) → ℝ := fun q => φ q.2.1 * B q.1
  have hBmeas : Measurable B := completedJumpBracketDensity_measurable_aux i F ω start a
  have hH : StronglyMeasurable H := by
    exact ((hφm.comp measurable_snd.fst).mul (hBmeas.comp measurable_fst)).stronglyMeasurable
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      φ (z.1 (a + 1)) * B (X z) := rfl
  have hfun : (fun z => φ (z.1 (a + 1)) * B (X z)) =
      fun z => H (X z, Y z) := funext fun z => (hXY z).symm
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1))
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start (a + 1)
  have hφP : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) => φ (z.1 (a + 1))) P := by
    exact ((hlaw.measurePreserving ((measurable_pi_apply (a + 1)).comp measurable_fst)).integrable_comp
      hφm.aestronglyMeasurable).2 hφi
  have hBstrong : StronglyMeasurable (fun z => B (X z)) := by
    exact (stronglyMeasurable_completedJumpBracketDensity i F ω start (a + 1)).mono
      (completedJumpFiltration.le (a + 1))
  have hBbound : ∀ᵐ z ∂P, ‖B (X z)‖ ≤ completedJumpEnergyCap i F ω start := by
    filter_upwards with z
    change ‖completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z)‖ ≤ _
    rw [Real.norm_of_nonneg (completedJumpNextSecondMoment_nonneg i F ω start
      (completedJumpPrefix a z))]
    exact completedJumpBracketDensity_le_energyCap i F ω start (a + 1) z
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact hφP.mul_bdd hBstrong.aestronglyMeasurable hBbound
  have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
  have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
    condDistrib_completedJumpNext ω start a
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      completedJumpNextKernel ω start a (X z) := ae_of_ae_map hX.aemeasurable hdist
  have hlocal (p : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
      (∫ y, H (p, y) ∂completedJumpNextKernel ω start a p) =
        B p * ∫ r, φ r ∂expMeasure (2 : ℝ) := by
    simp only [completedJumpNextKernel, Kernel.prod_apply, Kernel.const_apply,
      Kernel.prodMkLeft_apply, H]
    change (∫ y : ℝ × Choice, φ y.1 * B p
      ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) = _
    calc
      _ = (∫ y : ℝ × Choice, φ y.1
          ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) * B p :=
        integral_mul_const _ _
      _ = (∫ r, φ r ∂expMeasure (2 : ℝ)) * B p := by
        rw [integral_fun_fst, probReal_univ, one_smul]
      _ = _ := mul_comm _ _
  change P[fun z => φ (z.1 (a + 1)) * B (X z) |
    (Filtration.piLE a).prod (Filtration.piLE a)] =ᵐ[P] fun z => B (X z) * _
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P] _
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk, hlocal]

/-- The same transform at the initial bottom filtration reduces to its exact
independent-product integral. -/
lemma integral_initialHoldingTransform
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (φ : ℝ → ℝ) (hφm : Measurable φ) :
    (∫ z, φ (z.1 0) * completedJumpInitialSecondMoment i F ω start
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
    completedJumpInitialSecondMoment i F ω start * ∫ r, φ r ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Q := (expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure
  let B := completedJumpInitialSecondMoment i F ω start
  let H : ℝ × Choice → ℝ := fun y => φ y.1 * B
  have hHm : StronglyMeasurable H := (hφm.comp measurable_fst).mul measurable_const |>.stronglyMeasurable
  have htransport := (hasLaw_initialHoldingChoice ω start).integral_comp
    (f := H) hHm.aestronglyMeasurable
  change (∫ z, H ((fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)) z) ∂P) = _
  calc
    _ = (∫ z, (H ∘ fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)) z ∂P) := rfl
    _ = ∫ y, H y ∂Q := htransport
    _ = (∫ y : ℝ × Choice, φ y.1 ∂Q) * B := integral_mul_const _ _
    _ = (∫ r, φ r ∂expMeasure (2 : ℝ)) * B := by rw [integral_fun_fst, probReal_univ, one_smul]
    _ = B * ∫ r, φ r ∂expMeasure (2 : ℝ) := mul_comm _ _

/-- Real occupation-defect increment before the next arrival. -/
def holdingBracketDefectIncrement (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) : ℝ :=
  centeredHoldingReal (z.1 k) * completedJumpBracketDensity i F ω start k z

lemma holdingBracketDefectIncrement_eq_clock (clock : JumpClock)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    2 * (clock.holdingTime k - 1 / 2) * completedJumpBracketDensity i F ω start k z =
      centeredHoldingReal (clock.holdingTime k) *
        completedJumpBracketDensity i F ω start k z := rfl

lemma integrable_holdingBracketDefectIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (holdingBracketDefectIncrement i F ω start k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 k)
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start k
  have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) => centeredHoldingReal (z.1 k)) P := by
    exact ((hlaw.measurePreserving ((measurable_pi_apply k).comp measurable_fst)).integrable_comp
      measurable_centeredHoldingReal.aestronglyMeasurable).2 integrable_centeredHoldingReal
  have hB := (stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
    (completedJumpFiltration.le k)
  apply hφ.mul_bdd hB.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (completedJumpBracketDensity_nonneg i F ω start k z)]
  exact completedJumpBracketDensity_le_energyCap i F ω start k z

lemma stronglyMeasurable_holdingBracketDefectIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration (k + 1)]
      (holdingBracketDefectIncrement i F ω start k) := by
  have hB := (stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
    (completedJumpFiltration.mono (Nat.le_succ k))
  cases k with
  | zero =>
      have hT0 : Measurable[Filtration.piLE 0 (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T 0) := measurable_eval_piLE 0 0 le_rfl
      have hEval : Measurable[(Filtration.piLE 0 (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE 0 (X := fun _ : ℕ => Choice))]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0) :=
        hT0.comp (Measurable.of_comap_le le_sup_left)
      have hT : StronglyMeasurable[(Filtration.piLE 0 (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE 0 (X := fun _ : ℕ => Choice))]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0) := hEval.stronglyMeasurable
      change StronglyMeasurable[completedJumpFiltration (0 + 1)] _
      exact ((measurable_centeredHoldingReal.comp hT.measurable).stronglyMeasurable).mul hB
  | succ a =>
      have hT0 : Measurable[Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T (a + 1)) := measurable_eval_piLE (a + 1) (a + 1) le_rfl
      have hEval : Measurable[(Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE (a + 1) (X := fun _ : ℕ => Choice))]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1)) :=
        hT0.comp (Measurable.of_comap_le le_sup_left)
      have hT : StronglyMeasurable[(Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE (a + 1) (X := fun _ : ℕ => Choice))]
          (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1)) := hEval.stronglyMeasurable
      exact ((measurable_centeredHoldingReal.comp hT.measurable).stronglyMeasurable).mul hB

/-- Conditional centering of the defect increment, with the initial case kept
separate from the successor product kernel. -/
theorem condExp_holdingBracketDefectIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[holdingBracketDefectIncrement i F ω start k |
      completedJumpFiltration k] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start] 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  cases k with
  | zero =>
      have hcond := integral_initialHoldingTransform i F ω start centeredHoldingReal
        measurable_centeredHoldingReal
      change P[holdingBracketDefectIncrement i F ω start 0 | ⊥] =ᵐ[P] 0
      rw [condExp_bot]
      simp only [holdingBracketDefectIncrement, completedJumpBracketDensity] at hcond ⊢
      rw [hcond, integral_centeredHoldingReal, mul_zero]
      filter_upwards with z
      rfl
  | succ a =>
      have hcond := condExp_nextHoldingTransform i F ω start centeredHoldingReal
        measurable_centeredHoldingReal integrable_centeredHoldingReal a
      change P[holdingBracketDefectIncrement i F ω start (a + 1) |
        (Filtration.piLE a).prod (Filtration.piLE a)] =ᵐ[P] 0
      change P[fun z => centeredHoldingReal (z.1 (a + 1)) *
        completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z) |
        (Filtration.piLE a).prod (Filtration.piLE a)] =ᵐ[P] 0
      filter_upwards [hcond] with z hz
      simpa only [integral_centeredHoldingReal, mul_zero, Pi.zero_apply] using hz

lemma norm_holdingBracketDefectIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    ‖holdingBracketDefectIncrement i F ω start k z‖ =
      |centeredHoldingReal (z.1 k)| * completedJumpBracketDensity i F ω start k z := by
  rw [holdingBracketDefectIncrement, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (completedJumpBracketDensity_nonneg i F ω start k z)]

/-- The exact absolute conditional bound used for stopped integrability. -/
lemma condExp_norm_holdingBracketDefectIncrement
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[fun z =>
        ‖holdingBracketDefectIncrement i F ω start k z‖ | completedJumpFiltration k] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
    fun z => completedJumpBracketDensity i F ω start k z *
      ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hφm : Measurable (fun r => |centeredHoldingReal r|) := measurable_centeredHoldingReal.abs
  have hφi := integrable_abs_centeredHoldingReal
  simp_rw [norm_holdingBracketDefectIncrement]
  cases k with
  | zero =>
      change P[fun z => |centeredHoldingReal (z.1 0)| *
        completedJumpInitialSecondMoment i F ω start | ⊥] =ᵐ[P] _
      rw [condExp_bot]
      have hcond := integral_initialHoldingTransform i F ω start
        (fun r => |centeredHoldingReal r|) hφm
      filter_upwards with z
      exact hcond
  | succ a =>
      exact condExp_nextHoldingTransform i F ω start
        (fun r => |centeredHoldingReal r|) hφm hφi a

/-- Cumulative centered-holding defect on the original clock/choice coordinates. -/
noncomputable def holdingBracketDefectProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  ∑ k ∈ Finset.range n, holdingBracketDefectIncrement i F ω start k

lemma holdingBracketDefectProcess_succ (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    holdingBracketDefectProcess i F ω start (n + 1) z =
      holdingBracketDefectProcess i F ω start n z +
        holdingBracketDefectIncrement i F ω start n z := by
  simp [holdingBracketDefectProcess, Finset.sum_range_succ]

lemma adapted_holdingBracketDefectProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (holdingBracketDefectProcess i F ω start) := by
  intro n
  unfold holdingBracketDefectProcess
  apply Finset.stronglyMeasurable_sum
  intro k hk
  apply (stronglyMeasurable_holdingBracketDefectIncrement i F ω start k).mono
  exact completedJumpFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))

lemma integrable_holdingBracketDefectProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (holdingBracketDefectProcess i F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold holdingBracketDefectProcess
  exact integrable_finsetSum' _ fun k _ => integrable_holdingBracketDefectIncrement i F ω start k

/-- The centered-holding defect is a genuine discrete martingale for the
completed-arrival filtration. -/
theorem martingale_holdingBracketDefectProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (holdingBracketDefectProcess i F ω start) completedJumpFiltration
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  apply martingale_nat (adapted_holdingBracketDefectProcess i F ω start)
    (integrable_holdingBracketDefectProcess i F ω start)
  intro n
  have hadd := condExp_add (μ := P)
    (integrable_holdingBracketDefectProcess i F ω start n)
    (integrable_holdingBracketDefectIncrement i F ω start n) (completedJumpFiltration n)
  have hself := condExp_of_stronglyMeasurable (completedJumpFiltration.le n)
    (adapted_holdingBracketDefectProcess i F ω start n)
    (integrable_holdingBracketDefectProcess i F ω start n)
  have hzero := condExp_holdingBracketDefectIncrement i F ω start n
  apply EventuallyEq.symm
  filter_upwards [hadd, hzero] with z hz_add hz_zero
  change P[holdingBracketDefectProcess i F ω start (n + 1) |
    completedJumpFiltration n] z = holdingBracketDefectProcess i F ω start n z
  rw [show holdingBracketDefectProcess i F ω start (n + 1) =
    holdingBracketDefectProcess i F ω start n + holdingBracketDefectIncrement i F ω start n from
      funext (holdingBracketDefectProcess_succ i F ω start n)]
  rw [hz_add]
  simp only [Pi.add_apply]
  rw [hself, hz_zero]
  simp

lemma completedHoldingBracketDefect_eq_good_process
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    completedHoldingBracketDefect (goodJumpClock z.1 hg) i F ω start n z =
      holdingBracketDefectProcess i F ω start n z := by
  unfold completedHoldingBracketDefect holdingBracketDefectProcess
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [goodJumpClock_holdingTime_eq_quenchedGap z hg]
  rfl

lemma stoppedValue_holdingBracketDefectProcess_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    stoppedValue (holdingBracketDefectProcess i F ω start) (firstArrivalAfter s) z =
      completedHoldingBracketDefect (goodJumpClock z.1 hg) i F ω start (k + 1) z := by
  change holdingBracketDefectProcess i F ω start ((firstArrivalAfter s z).untopA) z = _
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk,
    completedHoldingBracketDefect_eq_good_process z hg]
  rfl

/-- Uniform absolute conditional bound constant for the occupation defect. -/
noncomputable def holdingBracketDefectL1Bound (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℝ :=
  completedJumpEnergyCap i F ω start * ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)

lemma holdingBracketDefectL1Bound_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : 0 ≤ holdingBracketDefectL1Bound i F ω start := by
  exact mul_nonneg (completedJumpEnergyCap_nonneg i F ω start)
    (integral_nonneg fun _ => abs_nonneg _)

/-- The exact conditional product kernel yields the same absolute increment
bound on every set of the corresponding completed-arrival past. -/
theorem setIntegral_norm_holdingBracketDefectIncrement_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (A : Set ((ℕ → ℝ) × (ℕ → Choice)))
    (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖holdingBracketDefectIncrement i F ω start k z‖
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
    holdingBracketDefectL1Bound i F ω start *
      (dynkinQuenchedClockSkeletonLaw ω start).real A := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let L : ℝ := ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
  have hcond := condExp_norm_holdingBracketDefectIncrement i F ω start k
  have hset := setIntegral_condExp (μ := P) (m := completedJumpFiltration k)
    (completedJumpFiltration.le k) (integrable_holdingBracketDefectIncrement i F ω start k).norm hA
  have hambient : MeasurableSet A := (completedJumpFiltration.le k) A hA
  calc
    _ = ∫ z in A, P[fun z => ‖holdingBracketDefectIncrement i F ω start k z‖ |
        completedJumpFiltration k] z ∂P := hset.symm
    _ = ∫ z in A, completedJumpBracketDensity i F ω start k z * L ∂P := by
      apply integral_congr_ae
      exact ae_restrict_of_ae hcond
    _ ≤ ∫ _z in A, completedJumpEnergyCap i F ω start * L ∂P := by
      apply setIntegral_mono_on
        ((integrable_completedJumpBracketDensity i F ω start k).mul_const L).integrableOn
        (integrable_const _).integrableOn hambient
      intro z _hz
      exact mul_le_mul_of_nonneg_right (completedJumpBracketDensity_le_energyCap
        i F ω start k z) (integral_nonneg fun _ => abs_nonneg _)
    _ = holdingBracketDefectL1Bound i F ω start * P.real A := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      dsimp [holdingBracketDefectL1Bound, L]
      ring

lemma setIntegral_norm_holdingBracketDefectProcess_step_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (A : Set ((ℕ → ℝ) × (ℕ → Choice)))
    (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖holdingBracketDefectProcess i F ω start (k + 1) z -
      holdingBracketDefectProcess i F ω start k z‖
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
    holdingBracketDefectL1Bound i F ω start *
      (dynkinQuenchedClockSkeletonLaw ω start).real A := by
  simpa only [holdingBracketDefectProcess_succ, add_sub_cancel_left] using
    setIntegral_norm_holdingBracketDefectIncrement_le i F ω start k A hA

/-- First-arrival occupation defect is integrable by the same summable
stopping tail already controlling the completed-arrival bracket. -/
theorem integrable_holdingBracketDefectProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_stoppedValue_of_summable_tail
    (martingale_holdingBracketDefectProcess i F ω start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (holdingBracketDefectL1Bound_nonneg i F ω start)
    (setIntegral_norm_holdingBracketDefectProcess_step_le i F ω start)
    (summable_tail_firstArrivalAfter ω start s)

/-- The stopped centered-holding defect has exactly zero expectation. -/
theorem integral_holdingBracketDefectProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (∫ z, stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  rw [integral_stoppedValue_of_summable_tail
    (martingale_holdingBracketDefectProcess i F ω start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (holdingBracketDefectL1Bound_nonneg i F ω start)
    (setIntegral_norm_holdingBracketDefectProcess_step_le i F ω start)
    (summable_tail_firstArrivalAfter ω start s)]
  simp [holdingBracketDefectProcess]

/-- Total realized-clock physical occupation through the first arrival strictly
after `s`. The regular-fallback clock is retained on the bad fibre. -/
noncomputable def firstArrivalPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  ∫ u in (0 : ℝ)..(realizedJumpClock z.1).jumpTime
      ((firstArrivalAfter s z).untopA - 1),
    physicalJumpBracketDensity i F ω start ((realizedJumpClock z.1).count u) z

lemma firstArrivalPhysicalBracketOccupation_eq_good_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    firstArrivalPhysicalBracketOccupation i F ω start s z =
      ∫ u in (0 : ℝ)..(goodJumpClock z.1 hg).jumpTime k,
        physicalJumpBracketDensity i F ω start ((goodJumpClock z.1 hg).count u) z := by
  unfold firstArrivalPhysicalBracketOccupation
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
  change (∫ u in (0 : ℝ)..(realizedJumpClock z.1).jumpTime k, _) = _
  rw [realizedJumpClock_of_good z.1 hg]

lemma ae_goodRateTwoGaps_independentQuenchedLaw (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact ae_goodRateTwoGaps_dynkin ω start

/-- Almost-everywhere fixed-time second moment with true next-arrival physical
occupation. Only the already explicit holding defect, compensated square, and
unfinished self/cross residue occur on the right. -/
theorem normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ))) =ᵐ[independentQuenchedLaw ω start]
    fun z => firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z -
      stoppedValue (holdingBracketDefectProcess i F ω start) (firstArrivalAfter (s : ℝ)) z +
      completedJumpTerminalCompensatedSquare i F ω start (firstArrivalAfter (s : ℝ)) z +
      unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z) := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hg
  let c := goodJumpClock z.1 hg
  let k := c.count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k := mem_quenchedStraddle_count z hg s.coe_nonneg
  have h := normSq_continuousCorrectedProcess_straddle_eq_physicalOccupation
    z hg i F ω start hk
  rw [firstArrivalPhysicalBracketOccupation_eq_good_straddle z hg i F ω start hk,
    stoppedValue_holdingBracketDefectProcess_straddle z hg i F ω start hk,
    realizedJumpClock_of_good z.1 hg]
  exact h

/-- Integrability of the actual physical occupation follows from the proved
second-moment and residue bounds; it is not introduced as an assumption. -/
theorem integrable_firstArrivalPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ))
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ))
  let D := fun z => stoppedValue (holdingBracketDefectProcess i F ω start)
    (firstArrivalAfter (s : ℝ)) z
  let C := fun z => completedJumpTerminalCompensatedSquare i F ω start
    (firstArrivalAfter (s : ℝ)) z
  let R := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z)
  have hX : Integrable X P := by
    have h := (RealTimeSecondMoment.memLp_realizedContinuousCorrectedProcess_two
      i F ω start s).integrable_norm_pow (by norm_num)
    simpa only [X, Complex.normSq_eq_norm_sq] using h
  have hD : Integrable D P := by
    change Integrable (stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) P
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_holdingBracketDefectProcess_firstArrivalAfter i F ω start s
  have hC : Integrable C P := by
    change Integrable (completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ))) P
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg)
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hR : Integrable R P :=
    RealTimeSecondMoment.integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s
  have hid := normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation
    i F ω start s
  have hsum : Integrable (fun z => X z + D z - C z - R z) P := ((hX.add hD).sub hC).sub hR
  apply hsum.congr
  filter_upwards [hid] with z hz
  dsimp only [X, D, C, R]
  rw [hz]
  ring

/-- **Integrated physically normalized second-moment relation.** The first
term is a genuine occupied-time bracket through the first arrival after `s`,
with the actual rate-two outgoing jump density. The centered-holding defect and
terminal compensated square have both been integrated and vanish; the original
unfinished self/cross residue remains intact. -/
theorem integral_normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation_add_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    (∫ z, firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z
      ∂independentQuenchedLaw ω start) +
    ∫ z, unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z) ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let O := firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ)
  let D := fun z => stoppedValue (holdingBracketDefectProcess i F ω start)
    (firstArrivalAfter (s : ℝ)) z
  let C := fun z => completedJumpTerminalCompensatedSquare i F ω start
    (firstArrivalAfter (s : ℝ)) z
  let R := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z)
  have hO : Integrable O P := integrable_firstArrivalPhysicalBracketOccupation i F ω start s
  have hD : Integrable D P := by
    change Integrable (stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) P
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_holdingBracketDefectProcess_firstArrivalAfter i F ω start s
  have hC : Integrable C P := by
    change Integrable (completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ))) P
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg)
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hR : Integrable R P :=
    RealTimeSecondMoment.integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s
  have hid := normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation
    i F ω start s
  have hDint : (∫ z, D z ∂P) = 0 := by
    change (∫ z, stoppedValue (holdingBracketDefectProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z ∂P) = 0
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_holdingBracketDefectProcess_firstArrivalAfter i F ω start s
  have hCint : (∫ z, C z ∂P) = 0 := by
    change (∫ z, completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ)) z ∂P) = 0
    dsimp only [P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg)
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  change (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)) ∂P) = (∫ z, O z ∂P) + ∫ z, R z ∂P
  calc
    _ = ∫ z, (O z - D z + C z + R z) ∂P := integral_congr_ae hid
    _ = ((∫ z, O z ∂P) - ∫ z, D z ∂P) + (∫ z, C z ∂P) + ∫ z, R z ∂P := by
      rw [integral_add (μ := P) (f := fun z => O z - D z + C z) (g := R)
        ((hO.sub hD).add hC) hR,
        integral_add (μ := P) (f := fun z => O z - D z) (g := C) (hO.sub hD) hC,
        integral_sub (μ := P) (f := O) (g := D) hO hD]
    _ = _ := by rw [hDint, hCint]; ring

/-- Exact complex scaling of the physical occupation/bracket relation. -/
theorem integral_normSq_scaled_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (c : ℂ) :
    (∫ z, Complex.normSq (c * continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    Complex.normSq c *
      ((∫ z, firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z
        ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z) ∂independentQuenchedLaw ω start) := by
  calc
    _ = ∫ z, Complex.normSq c * Complex.normSq
        (continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ))
        ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact Complex.normSq_mul _ _
    _ = Complex.normSq c * ∫ z, Complex.normSq
        (continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ))
        ∂independentQuenchedLaw ω start := integral_const_mul _ _
    _ = _ := by rw [
      integral_normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation_add_residue]

end

end SquareIce.FullPlaneWalk.PhysicalOccupationBracket
