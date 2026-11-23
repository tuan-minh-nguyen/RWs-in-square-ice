import SquareIce.TorusLimit.ConditionalCylinderMixing
import SquareIce.TorusLimit.Symmetry

/-!
# Exact finite cardinalities of the two winding sectors

The conditional-mixing file compares balanced, both-zero-winding, and
unconditioned torus laws through changing winding events. This module evaluates
those probabilities as literal finite cardinality ratios. In particular every
positive even torus has strictly positive finite-volume sector probabilities,
and the product of the two conditioning probabilities is exactly the
unconditioned probability of both zero-winding constraints. Actual torus
transposition equates the two unconditioned winding marginals and yields the
reverse-conditioning Bayes formula.

These are finite-volume assertions only. The explicit lower bounds have
`k`-dependent finite-state-space denominators and do not prove the nonzero
asymptotic sector probabilities required by the DKKLM comparison, spatial
mixing, or uniqueness of a full-plane Gibbs limit.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Real-valued uniform-measure probability as an explicit cardinality ratio. -/
lemma uniformMeasure_real_apply_card (n : ℕ) [NeZero n]
    (s : Set (IceEnvironment n)) [Fintype s] :
    (uniformMeasure n).real s =
      (Fintype.card s : ℝ) / Fintype.card (IceEnvironment n) := by
  classical
  rw [Measure.real_def, uniformMeasure_apply]
  simp

/-- The same cardinality formula on the balanced subtype. -/
lemma balancedMeasure_real_apply_card (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)]
    (s : Set (BalancedEnvironment n)) [Fintype s] :
    (balancedMeasure n).real s =
      (Fintype.card s : ℝ) / Fintype.card (BalancedEnvironment n) := by
  classical
  rw [Measure.real_def]
  unfold balancedMeasure
  erw [PMF.toMeasure_uniformOfFintype_apply s trivial]
  simp

/-- The configurations in the balanced sector satisfying the additional
horizontal zero-winding condition, as a subtype of the balanced sector. -/
def BalancedZeroHorizontalEnvironment (n : ℕ) [NeZero n] :=
  {ω : BalancedEnvironment n // ZeroHorizontalWinding ω.1}

noncomputable instance balancedZeroHorizontalFintype (n : ℕ) [NeZero n] :
    Fintype (BalancedZeroHorizontalEnvironment n) := by
  classical
  exact Subtype.fintype _

/-- Canonical equivalence between the iterated balanced/horizontal subtype and
the actual both-zero-winding state space. -/
def balancedZeroHorizontalEquiv (n : ℕ) [NeZero n] :
    BalancedZeroHorizontalEnvironment n ≃ ZeroWindingEnvironment n where
  toFun ω :=
    { val := ω.1.1
      property := ⟨ω.1.2, ω.2⟩ }
  invFun ω :=
    { val := { val := ω.1, property := ω.2.1 }
      property := ω.2.2 }
  left_inv ω := by rfl
  right_inv ω := by rfl

@[simp] lemma card_balancedZeroHorizontalEnvironment (n : ℕ) [NeZero n] :
    Fintype.card (BalancedZeroHorizontalEnvironment n) =
      Fintype.card (ZeroWindingEnvironment n) :=
  Fintype.card_congr (balancedZeroHorizontalEquiv n)

/-- The preimage of balancedness in the finite torus state space has exactly
the cardinality of the actual balanced sector. -/
lemma preimage_verticalPeriodProbability (n : ℕ) [NeZero n] :
    (finiteVolumeMeasure n).real (verticalPeriodZero n) =
      (uniformMeasure n).real {ω | Balanced ω} := by
  unfold finiteVolumeMeasure
  rw [Measure.real_def, Measure.map_apply (measurable_periodicLift n)
    (measurableSet_verticalPeriodZero n), preimage_verticalPeriodZero]
  rfl

/-- Exact finite-volume formula for the probability of DKKLM balancedness under
the actual unconditioned positive-even torus law. -/
theorem evenTorusVerticalPeriodProbability_eq_card (k : ℕ) :
    evenTorusVerticalPeriodProbability k =
      (Fintype.card (BalancedEnvironment (2 * (k + 1))) : ℝ) /
        Fintype.card (IceEnvironment (2 * (k + 1))) := by
  classical
  change (finiteVolumeMeasure (2 * (k + 1))).real
    (verticalPeriodZero (2 * (k + 1))) = _
  rw [preimage_verticalPeriodProbability]
  exact uniformMeasure_real_apply_card (2 * (k + 1)) {ω | Balanced ω}

/-- The transpose of a torus configuration exchanges the balanced constraint
with the other zero-winding constraint. -/
lemma zeroHorizontalWinding_transpose {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    ZeroHorizontalWinding (transpose ω) ↔ Balanced ω := Iff.rfl

/-- The same coordinate computation in the opposite orientation. -/
lemma balanced_transpose {n : ℕ} [NeZero n] (ω : IceEnvironment n) :
    Balanced (transpose ω) ↔ ZeroHorizontalWinding ω := Iff.rfl

/-- The finite state space for the transposed balanced event. -/
def HorizontalZeroWindingEnvironment (n : ℕ) [NeZero n] :=
  {ω : IceEnvironment n // ZeroHorizontalWinding ω}

noncomputable instance horizontalZeroWindingFintype (n : ℕ) [NeZero n] :
    Fintype (HorizontalZeroWindingEnvironment n) := by
  classical
  exact Subtype.fintype _

/-- Transposition restricts to an equivalence between the balanced and
horizontal-zero-winding sectors. -/
def balancedTransposeEquiv (n : ℕ) [NeZero n] :
    BalancedEnvironment n ≃ HorizontalZeroWindingEnvironment n :=
  (transposeEquiv n).subtypeEquiv (fun ω => (zeroHorizontalWinding_transpose ω).symm)

@[simp] lemma card_horizontalZeroWindingEnvironment (n : ℕ) [NeZero n] :
    Fintype.card (HorizontalZeroWindingEnvironment n) =
      Fintype.card (BalancedEnvironment n) :=
  (Fintype.card_congr (balancedTransposeEquiv n)).symm

/-- Probability of the other zero-winding constraint under the actual
unconditioned positive-even torus law. -/
noncomputable def evenTorusHorizontalPeriodProbability (k : ℕ) : ℝ :=
  (evenTorusProbability k : Measure Environment).real
    (horizontalPeriodZero (2 * (k + 1)))

/-- Cardinality formula for the transposed winding marginal. -/
theorem evenTorusHorizontalPeriodProbability_eq_card (k : ℕ) :
    evenTorusHorizontalPeriodProbability k =
      (Fintype.card (HorizontalZeroWindingEnvironment (2 * (k + 1))) : ℝ) /
        Fintype.card (IceEnvironment (2 * (k + 1))) := by
  classical
  let n := 2 * (k + 1)
  change (finiteVolumeMeasure n).real (horizontalPeriodZero n) = _
  unfold finiteVolumeMeasure
  rw [Measure.real_def, Measure.map_apply (measurable_periodicLift n)
    (measurableSet_horizontalPeriodZero n), preimage_horizontalPeriodZero]
  exact uniformMeasure_real_apply_card n {ω | ZeroHorizontalWinding ω}

/-- The two unconditioned zero-winding marginals are exactly equal on every
square torus, by the actual torus transposition symmetry. -/
theorem evenTorusHorizontalPeriodProbability_eq_vertical (k : ℕ) :
    evenTorusHorizontalPeriodProbability k = evenTorusVerticalPeriodProbability k := by
  rw [evenTorusHorizontalPeriodProbability_eq_card,
    evenTorusVerticalPeriodProbability_eq_card,
    card_horizontalZeroWindingEnvironment]

/-- Exact finite-volume formula for the additional zero-horizontal-winding
probability after conditioning the actual torus law on balancedness. -/
theorem balancedHorizontalPeriodProbability_eq_card (k : ℕ) :
    balancedHorizontalPeriodProbability k =
      (Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) : ℝ) /
        Fintype.card (BalancedEnvironment (2 * (k + 1))) := by
  classical
  let n := 2 * (k + 1)
  change (balancedFiniteVolumeMeasure n).real (horizontalPeriodZero n) = _
  unfold balancedFiniteVolumeMeasure
  rw [Measure.real_def, Measure.map_apply (measurable_balancedLift n)
    (measurableSet_horizontalPeriodZero n)]
  have hpre :
      (fun ω : BalancedEnvironment n => periodicLift ω.1) ⁻¹'
          horizontalPeriodZero n =
        {ω | ZeroHorizontalWinding ω.1} := by
    ext ω
    change normalizedHeight (periodicLift ω.1) ((n : ℤ), 0) = 0 ↔ _
    exact Set.ext_iff.mp (preimage_horizontalPeriodZero n) ω.1
  rw [hpre]
  change (balancedMeasure n).real
    {ω : BalancedEnvironment n | ZeroHorizontalWinding ω.1} = _
  rw [balancedMeasure_real_apply_card]
  exact congrArg (fun m : ℕ => (m : ℝ) /
    Fintype.card (BalancedEnvironment n)) (card_balancedZeroHorizontalEnvironment n)

/-- Probability of both winding constraints under the actual unconditioned
positive-even torus law. -/
noncomputable def evenTorusZeroWindingProbability (k : ℕ) : ℝ :=
  (evenTorusProbability k : Measure Environment).real
    (verticalPeriodZero (2 * (k + 1)) ∩ horizontalPeriodZero (2 * (k + 1)))

/-- Exact cardinality formula for the unconditioned both-zero-winding event. -/
theorem evenTorusZeroWindingProbability_eq_card (k : ℕ) :
    evenTorusZeroWindingProbability k =
      (Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) : ℝ) /
        Fintype.card (IceEnvironment (2 * (k + 1))) := by
  classical
  let n := 2 * (k + 1)
  change (finiteVolumeMeasure n).real
    (verticalPeriodZero n ∩ horizontalPeriodZero n) = _
  unfold finiteVolumeMeasure
  rw [Measure.real_def, Measure.map_apply (measurable_periodicLift n)
    ((measurableSet_verticalPeriodZero n).inter
      (measurableSet_horizontalPeriodZero n))]
  have hpre :
      (periodicLift : IceEnvironment n → Environment) ⁻¹'
          (verticalPeriodZero n ∩ horizontalPeriodZero n) =
        {ω | ZeroWinding ω} := by
    rw [Set.preimage_inter, preimage_verticalPeriodZero, preimage_horizontalPeriodZero]
    ext ω
    exact (zeroWinding_iff_balanced_and_zeroHorizontalWinding ω).symm
  rw [hpre]
  exact uniformMeasure_real_apply_card n {ω | ZeroWinding ω}

/-- The tower of the two actual finite-volume conditioning probabilities. -/
theorem evenTorusVerticalPeriodProbability_mul_balancedHorizontalPeriodProbability
    (k : ℕ) :
    evenTorusVerticalPeriodProbability k * balancedHorizontalPeriodProbability k =
      evenTorusZeroWindingProbability k := by
  rw [evenTorusVerticalPeriodProbability_eq_card,
    balancedHorizontalPeriodProbability_eq_card,
    evenTorusZeroWindingProbability_eq_card]
  have hB : (Fintype.card (BalancedEnvironment (2 * (k + 1))) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card
      (BalancedEnvironment (2 * (k + 1))) ≠ 0)
  field_simp

/-- Bayes' formula for the second conditioning step: by transposition, its
probability is also the joint winding probability divided by the unconditioned
horizontal-winding marginal. All quantities are the actual finite torus ones. -/
theorem balancedHorizontalPeriodProbability_eq_zeroWinding_div_horizontal (k : ℕ) :
    balancedHorizontalPeriodProbability k =
      evenTorusZeroWindingProbability k / evenTorusHorizontalPeriodProbability k := by
  have hq : evenTorusVerticalPeriodProbability k ≠ 0 := by
    rw [evenTorusVerticalPeriodProbability_eq_card]
    positivity
  rw [evenTorusHorizontalPeriodProbability_eq_vertical,
    ← evenTorusVerticalPeriodProbability_mul_balancedHorizontalPeriodProbability]
  field_simp

/-- Unconditional strict positivity of balancedness at every positive even size. -/
theorem evenTorusVerticalPeriodProbability_pos (k : ℕ) :
    0 < evenTorusVerticalPeriodProbability k := by
  rw [evenTorusVerticalPeriodProbability_eq_card]
  positivity

/-- Unconditional strict positivity of the additional zero-winding probability
under the finite balanced torus law. -/
theorem balancedHorizontalPeriodProbability_pos (k : ℕ) :
    0 < balancedHorizontalPeriodProbability k := by
  rw [balancedHorizontalPeriodProbability_eq_card]
  positivity

/-- Unconditional strict positivity of the unconditioned both-zero-winding
finite-volume event. -/
theorem evenTorusZeroWindingProbability_pos (k : ℕ) :
    0 < evenTorusZeroWindingProbability k := by
  rw [← evenTorusVerticalPeriodProbability_mul_balancedHorizontalPeriodProbability]
  exact mul_pos (evenTorusVerticalPeriodProbability_pos k)
    (balancedHorizontalPeriodProbability_pos k)

/-- A completely explicit finite-volume lower bound. It is not uniform in `k`. -/
theorem one_div_card_le_evenTorusVerticalPeriodProbability (k : ℕ) :
    (1 : ℝ) / Fintype.card (IceEnvironment (2 * (k + 1))) ≤
      evenTorusVerticalPeriodProbability k := by
  rw [evenTorusVerticalPeriodProbability_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Fintype.card_pos : 0 <
    Fintype.card (BalancedEnvironment (2 * (k + 1))))

/-- A completely explicit lower bound for the second conditioning probability.
It is not uniform in `k`. -/
theorem one_div_card_le_balancedHorizontalPeriodProbability (k : ℕ) :
    (1 : ℝ) / Fintype.card (BalancedEnvironment (2 * (k + 1))) ≤
      balancedHorizontalPeriodProbability k := by
  rw [balancedHorizontalPeriodProbability_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Fintype.card_pos : 0 <
    Fintype.card (ZeroWindingEnvironment (2 * (k + 1))))

/-- Product form of the explicit finite lower bounds, again not uniform in `k`. -/
theorem one_div_card_le_evenTorusZeroWindingProbability (k : ℕ) :
    (1 : ℝ) / Fintype.card (IceEnvironment (2 * (k + 1))) ≤
      evenTorusZeroWindingProbability k := by
  rw [evenTorusZeroWindingProbability_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Fintype.card_pos : 0 <
    Fintype.card (ZeroWindingEnvironment (2 * (k + 1))))

end

end SquareIce.TorusLimit
