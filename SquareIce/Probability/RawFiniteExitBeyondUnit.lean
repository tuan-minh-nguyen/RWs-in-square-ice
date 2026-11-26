import SquareIce.Probability.RawFiniteExitProbability
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

/-!
# An explicit two-step exit beyond unit radius

On the native deterministic diagonal environment, east and south are the only
outgoing choices and each has mass one half at every vertex.  At radius `3/2`,
two skeleton steps exit exactly when their directed jumps agree.  The actual
conditional-choice kernel therefore gives the two-step exit probability `1/2`.

Requiring exactly two realized Poisson arrivals and equal first two choices
also gives the explicit real-time lower bound `exp (-(2*t)) * t^2`.  A separate
four-step path returns to its start after the first two steps and then exits;
the return genuinely delays the beyond-unit exit.

This is a fixed-environment, fixed-radius finite-prefix calculation.  It is not
a uniform-family escape estimate, a general Markov assertion, or a QIP input.
-/

open Function MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RawFiniteExitProbability
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

noncomputable section

/-- East, one of the two allowed choices in the diagonal environment. -/
def eastChoice : Choice := (0, true)

/-- South, the other allowed choice in the diagonal environment. -/
def southChoice : Choice := (1, false)

/-- The cylinder asking that the first two directed choices agree. -/
def firstTwoEqualEvent : Set (ℕ → Choice) := {C | C 0 = C 1}

private lemma norm_displacement_one (start : Lattice) (C : ℕ → Choice) :
    ‖SquareIce.euclideanEmbed (displacement start C 1)‖ = 1 := by
  have h := unitStep_increment_norm (isUnitStepPath_displacement start C) 0
  simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using h

private lemma displacement_two (start : Lattice) (C : ℕ → Choice) :
    displacement start C 2 = spatialJump (C 0) + spatialJump (C 1) := by
  simp [displacement_succ, displacement_zero]

private lemma sqNorm_add_spatialJump_self (c : Choice) :
    sqNorm (spatialJump c + spatialJump c) = 4 := by
  fin_cases c <;> norm_num [spatialJump, InfiniteVolume.step, sqNorm]

private lemma sqNorm_add_spatialJump_le_two_of_ne {c d : Choice} (h : c ≠ d) :
    sqNorm (spatialJump c + spatialJump d) ≤ 2 := by
  fin_cases c <;> fin_cases d <;>
    norm_num [spatialJump, InfiniteVolume.step, sqNorm] at *

private lemma norm_displacement_two_lt_threeHalves_of_ne
    (start : Lattice) (C : ℕ → Choice) (h : C 0 ≠ C 1) :
    ‖SquareIce.euclideanEmbed (displacement start C 2)‖ < 3 / 2 := by
  have hsq : ‖SquareIce.euclideanEmbed (displacement start C 2)‖ ^ 2 ≤ 2 := by
    rw [SquareIce.euclideanEmbed_norm_sq, displacement_two]
    exact sqNorm_add_spatialJump_le_two_of_ne h
  nlinarith [norm_nonneg (SquareIce.euclideanEmbed (displacement start C 2))]

/-- Two consecutive equal directed choices make the raw walk first exit at
index two, for every radius strictly above one and at most two. -/
theorem rawFirstExit_two_of_eq {a : ℝ} (ha : 1 < a) (ha2 : a ≤ 2)
    (start : Lattice) (C : ℕ → Choice) (h : C 0 = C 1) :
    rawFirstExit a start C = ((2 : ℕ) : WithTop ℕ) := by
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · have hsq : ‖SquareIce.euclideanEmbed (displacement start C 2)‖ ^ 2 = 4 := by
      rw [SquareIce.euclideanEmbed_norm_sq, displacement_two, ← h]
      exact sqNorm_add_spatialJump_self (C 0)
    nlinarith [norm_nonneg (SquareIce.euclideanEmbed (displacement start C 2))]
  · intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using
        (show (0 : ℝ) < a by linarith)
    · rw [norm_displacement_one]
      exact ha

/-- At radius `3/2`, exit by skeleton index two is exactly the cylinder of
consecutive equal directed choices.  Unequal choices are perpendicular or
reverse one another, so their second displacement is strictly inside. -/
theorem rawExitWithin_threeHalves_two (start : Lattice) :
    rawExitWithin (3 / 2 : ℝ) start 2 = firstTwoEqualEvent := by
  ext C
  constructor
  · intro hC
    obtain ⟨k, hk, hk2⟩ := (mem_rawExitWithin_iff (3 / 2 : ℝ) start 2 C).1 hC
    have hspec := (rawFirstExit_eq_coe_iff (3 / 2 : ℝ) start C k).1 hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      norm_num [displacement_zero, SquareIce.euclideanEmbed_zero] at hspec
    have hk1 : k ≠ 1 := by
      rintro rfl
      rw [norm_displacement_one] at hspec
      norm_num at hspec
    have hk' : k = 2 := by omega
    subst k
    by_contra hne
    exact (not_lt_of_ge hspec.1) (norm_displacement_two_lt_threeHalves_of_ne start C hne)
  · intro hC
    exact (mem_rawExitWithin_iff (3 / 2 : ℝ) start 2 C).2
      ⟨2, rawFirstExit_two_of_eq (by norm_num) (by norm_num) start C hC, le_rfl⟩

/-- A concrete path which goes east, west (returning to its start), then east
 twice. -/
def returnThenStraightChoices : ℕ → Choice
  | 0 => eastChoice
  | 1 => (0, false)
  | 2 => eastChoice
  | 3 => eastChoice
  | _ => southChoice

/-- The return path does not exit at index two or three; its first exit at
radius `3/2` is delayed to index four. -/
theorem rawFirstExit_returnThenStraightChoices (start : Lattice) :
    rawFirstExit (3 / 2 : ℝ) start returnThenStraightChoices =
      ((4 : ℕ) : WithTop ℕ) := by
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · have hsq : ‖SquareIce.euclideanEmbed
        (displacement start returnThenStraightChoices 4)‖ ^ 2 = 4 := by
      rw [SquareIce.euclideanEmbed_norm_sq]
      norm_num [displacement_succ, displacement_zero, returnThenStraightChoices,
        eastChoice, southChoice, spatialJump, InfiniteVolume.step, sqNorm]
    nlinarith [norm_nonneg (SquareIce.euclideanEmbed
      (displacement start returnThenStraightChoices 4))]
  · intro j hj
    have hsq : ‖SquareIce.euclideanEmbed
        (displacement start returnThenStraightChoices j)‖ ^ 2 ≤ 1 := by
      interval_cases j <;>
        rw [SquareIce.euclideanEmbed_norm_sq] <;>
        norm_num [displacement_succ, displacement_zero, returnThenStraightChoices,
          eastChoice, southChoice, spatialJump, InfiniteVolume.step, sqNorm]
    nlinarith [norm_nonneg (SquareIce.euclideanEmbed
      (displacement start returnThenStraightChoices j))]

private lemma diagonal_choicePMF (x : Lattice) (c : Choice) :
    choicePMF exitVisibilityDiagonalEnvironment x c =
      if c = eastChoice ∨ c = southChoice then 1 / 2 else 0 := by
  fin_cases c <;>
    norm_num [eastChoice, southChoice, choicePMF_apply, currentRate,
      currentForwardRate, currentBackwardRate, exitVisibilityDiagonalEnvironment,
      InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight,
      InfiniteVolume.step, ENNReal.ofReal_div_of_pos]

/-- The actual next-choice kernel on every one-choice prefix is the explicit
 east/south mass function.  The proof passes through the native `prefixState`;
 no current-state-only or restarted Markov law is asserted. -/
theorem diagonal_nextChoiceKernel_singleton (start : Lattice)
    (h : (i : Finset.Iic (0 : ℕ)) → Choice) (c : Choice) :
    nextChoiceKernel exitVisibilityDiagonalEnvironment start 0 h {c} =
      if c = eastChoice ∨ c = southChoice then 1 / 2 else 0 := by
  rw [nextChoiceKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
  exact diagonal_choicePMF (prefixState start h) c

private def zeroPrefixSecond (C : ℕ → Choice) :
    ((i : Finset.Iic (0 : ℕ)) → Choice) × Choice :=
  (frestrictLe 0 C, C 1)

private def sameZeroPrefixSecondEvent :
    Set (((i : Finset.Iic (0 : ℕ)) → Choice) × Choice) :=
  {q | q.1 ⟨0, by simp⟩ = q.2}

private lemma measurableSet_firstTwoEqualEvent :
    MeasurableSet firstTwoEqualEvent := by
  exact measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)

private lemma measurableSet_sameZeroPrefixSecondEvent :
    MeasurableSet sameZeroPrefixSecondEvent := by
  exact MeasurableSet.of_discrete

private lemma measure_sameZeroPrefixSecond_diagonal (start : Lattice) :
    (((skeletonLaw exitVisibilityDiagonalEnvironment start).map (frestrictLe 0)) ⊗ₘ
      nextChoiceKernel exitVisibilityDiagonalEnvironment start 0)
        sameZeroPrefixSecondEvent = 1 / 2 := by
  rw [Measure.compProd_apply measurableSet_sameZeroPrefixSecondEvent]
  have hk (h : (i : Finset.Iic (0 : ℕ)) → Choice) :
      nextChoiceKernel exitVisibilityDiagonalEnvironment start 0 h
          (Prod.mk h ⁻¹' sameZeroPrefixSecondEvent) =
        choicePMF exitVisibilityDiagonalEnvironment (prefixState start h)
          (h ⟨0, by simp⟩) := by
    rw [nextChoiceKernel_apply, show Prod.mk h ⁻¹' sameZeroPrefixSecondEvent =
      {h ⟨0, by simp⟩} by
        ext c
        simp [sameZeroPrefixSecondEvent, eq_comm]]
    exact PMF.toMeasure_apply_singleton
      (choicePMF exitVisibilityDiagonalEnvironment (prefixState start h))
      (h ⟨0, by simp⟩) (measurableSet_singleton _)
  simp_rw [hk]
  rw [skeletonLaw_map_frestrictLe_zero]
  rw [lintegral_map (measurable_of_countable _)
    (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => Choice)).symm.measurable]
  change (∫⁻ c : Choice,
    choicePMF exitVisibilityDiagonalEnvironment
      (prefixState start ((MeasurableEquiv.piUnique
        (fun _ : Finset.Iic (0 : ℕ) => Choice)).symm c)) c ∂
      (choicePMF exitVisibilityDiagonalEnvironment start).toMeasure) = 1 / 2
  rw [lintegral_fintype]
  have hs (c : Choice) :
      (choicePMF exitVisibilityDiagonalEnvironment start).toMeasure {c} =
        choicePMF exitVisibilityDiagonalEnvironment start c :=
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)
  simp_rw [hs, diagonal_choicePMF]
  rw [Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool, Fin.sum_univ_two, eastChoice, southChoice]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The equal-first-two cylinder has exact quenched mass `1/2`.  Its second
factor is evaluated by `nextChoiceKernel`, not assumed independent of the first
choice in a general environment. -/
theorem measure_firstTwoEqualEvent_diagonal (start : Lattice) :
    skeletonLaw exitVisibilityDiagonalEnvironment start firstTwoEqualEvent =
      1 / 2 := by
  have hlaw := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Choice)
    (μ₀ := (choicePMF exitVisibilityDiagonalEnvironment start).toMeasure)
    (κ := nextChoiceKernel exitVisibilityDiagonalEnvironment start) (a := 0)
  have hlaw' :
      (((skeletonLaw exitVisibilityDiagonalEnvironment start).map (frestrictLe 0)) ⊗ₘ
        nextChoiceKernel exitVisibilityDiagonalEnvironment start 0) =
      (skeletonLaw exitVisibilityDiagonalEnvironment start).map zeroPrefixSecond := by
    exact hlaw
  have hset : zeroPrefixSecond ⁻¹' sameZeroPrefixSecondEvent = firstTwoEqualEvent := by
    ext C
    rfl
  calc
    skeletonLaw exitVisibilityDiagonalEnvironment start firstTwoEqualEvent =
        skeletonLaw exitVisibilityDiagonalEnvironment start
          (zeroPrefixSecond ⁻¹' sameZeroPrefixSecondEvent) :=
      congrArg (skeletonLaw exitVisibilityDiagonalEnvironment start) hset.symm
    _ = (skeletonLaw exitVisibilityDiagonalEnvironment start).map
          zeroPrefixSecond sameZeroPrefixSecondEvent :=
      (Measure.map_apply
        ((measurable_frestrictLe 0).prodMk (measurable_pi_apply 1))
        measurableSet_sameZeroPrefixSecondEvent).symm
    _ = (((skeletonLaw exitVisibilityDiagonalEnvironment start).map
          (frestrictLe 0)) ⊗ₘ
        nextChoiceKernel exitVisibilityDiagonalEnvironment start 0)
          sameZeroPrefixSecondEvent :=
      congrArg (fun μ : Measure (((i : Finset.Iic (0 : ℕ)) → Choice) × Choice) =>
        μ sameZeroPrefixSecondEvent) hlaw'.symm
    _ = 1 / 2 := measure_sameZeroPrefixSecond_diagonal start

/-- Exact beyond-unit two-step exit probability on the native diagonal
 environment. -/
theorem measureReal_rawExitWithin_threeHalves_two_diagonal (start : Lattice) :
    (skeletonLaw exitVisibilityDiagonalEnvironment start).real
        (rawExitWithin (3 / 2 : ℝ) start 2) = 1 / 2 := by
  rw [rawExitWithin_threeHalves_two, measureReal_def,
    measure_firstTwoEqualEvent_diagonal]
  norm_num

/-- A realized-clock finite-prefix lower bound at radius `3/2`.  Exactly two
arrivals and equal first two choices suffice, and the product law gives the
explicit positive majorand `exp (-(2*t)) * t^2`. -/
theorem measureReal_realizedRawExitEvent_threeHalves_lower
    (start : Lattice) (t : ℝ≥0) :
    Real.exp (-(2 * (t : ℝ))) * (t : ℝ) ^ 2 ≤
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start).real
        (realizedRawExitEvent (3 / 2 : ℝ) start t) := by
  let W : Set QuenchedSpace :=
    {g | realizedCount g t = 2} ×ˢ firstTwoEqualEvent
  have hsub : W ⊆ realizedRawExitEvent (3 / 2 : ℝ) start t := by
    rintro ⟨g, C⟩ ⟨hg, hC⟩
    change ∃ k : ℕ, rawFirstExit (3 / 2 : ℝ) start C = (k : WithTop ℕ) ∧
      k ≤ realizedCount g t
    exact ⟨2, rawFirstExit_two_of_eq (by norm_num) (by norm_num) start C hC,
      le_of_eq hg.symm⟩
  have hclock : rateTwoGapLaw.real {g | realizedCount g t = 2} =
      SquareIce.rateTwoPoissonWeight (t : ℝ) 2 := by
    have hm : MeasurableSet {n : ℕ | n = 2} := measurableSet_singleton 2
    calc
      _ = (poissonMeasure ((2 : ℝ≥0) * t)).real {2} := by
        simpa only [ofPred_eq_eq_singleton] using
          (hasLaw_realizedCount t).measureReal_eq hm
      _ = _ := SquareIce.FixedTimePoisson.poissonMeasure_real_singleton_rateTwo t 2
  have hskeleton : (skeletonLaw exitVisibilityDiagonalEnvironment start).real
      firstTwoEqualEvent = 1 / 2 := by
    rw [measureReal_def, measure_firstTwoEqualEvent_diagonal]
    norm_num
  have hW : (independentQuenchedLaw exitVisibilityDiagonalEnvironment start).real W =
      Real.exp (-(2 * (t : ℝ))) * (t : ℝ) ^ 2 := by
    change (rateTwoGapLaw.prod
      (skeletonLaw exitVisibilityDiagonalEnvironment start)).real
        ({g | realizedCount g t = 2} ×ˢ firstTwoEqualEvent) = _
    rw [measureReal_prod_prod, hclock, hskeleton]
    norm_num [SquareIce.rateTwoPoissonWeight]
    ring
  rw [← hW]
  exact measureReal_mono hsub (measure_ne_top _ _)

/-- The explicit beyond-unit lower bound is nonzero at every positive time. -/
theorem measureReal_realizedRawExitEvent_threeHalves_pos
    (start : Lattice) {t : ℝ≥0} (ht : 0 < t) :
    0 < (independentQuenchedLaw exitVisibilityDiagonalEnvironment start).real
      (realizedRawExitEvent (3 / 2 : ℝ) start t) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  exact (mul_pos (Real.exp_pos _) (sq_pos_of_pos ht')).trans_le
    (measureReal_realizedRawExitEvent_threeHalves_lower start t)

end
end SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
