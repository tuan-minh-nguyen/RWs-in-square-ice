import SquareIce.TorusLimit.CylinderUniquenessTransfer

/-!
# Conditional fixed-cylinder mixing and the two winding sectors

The balanced and both-zero-winding positive-even torus laws are related by
conditioning on the changing event `horizontalPeriodZero`.  This module makes
the remaining probabilistic comparison explicit: if that event has a nonzero
limiting probability and is asymptotically independent of every *fixed* arrow
cylinder, then conditioning does not change the full-plane weak limit.

A second, analogous comparison starts from the actual unconditioned
positive-even square torus law.  The two comparisons compose, so finite
both-zero-winding logarithmic height bounds can be transferred to the common
full-plane limit once all their inputs have been supplied.

The argument only uses genuine conditional-law identities already present or
proved here, convergence of clopen cylinder probabilities, and the pi-system
transfer theorem.  It does not assert spatial mixing, positivity of
the winding probability, uniqueness of a Gibbs measure, or DCHLRR bounds.
Those remain explicit hypotheses.  No code is ported from the OAI checkout;
its probability modules contain no square-ice winding comparison theorem.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Probability of the additional horizontal winding constraint under the
actual balanced positive-even torus law. -/
noncomputable def balancedHorizontalPeriodProbability (k : ℕ) : ℝ :=
  (balancedProbability k : Measure Environment).real
    (horizontalPeriodZero (2 * (k + 1)))

/-- Probability of the intersection of that changing constraint with a set in
full-plane environment space. -/
noncomputable def balancedHorizontalPeriodIntersectionProbability
    (k : ℕ) (C : Set Environment) : ℝ :=
  (balancedProbability k : Measure Environment).real
    (horizontalPeriodZero (2 * (k + 1)) ∩ C)

/-- Exact conditional-probability formula for the actual both-zero-winding
law.  It remains valid when the conditioning probability is zero, with Lean's
convention `x / 0 = 0`; no artificial positivity premise is introduced. -/
theorem zeroWindingProbability_real_apply (k : ℕ) (C : Set Environment) :
    (zeroWindingProbability k : Measure Environment).real C =
      balancedHorizontalPeriodIntersectionProbability k C /
        balancedHorizontalPeriodProbability k := by
  unfold balancedHorizontalPeriodIntersectionProbability balancedHorizontalPeriodProbability
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  simp only [Measure.real_def, ProbabilityTheory.cond_apply
    (measurableSet_horizontalPeriodZero (2 * (k + 1))), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  ring

/-- Weak convergence gives convergence of every fixed finite-arrow-cylinder
probability, since such a cylinder is clopen. -/
theorem tendsto_probability_real_of_mem_finiteArrowCylinders
    {μ : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hlim : Tendsto μ atTop (𝓝 π))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun k => (μ k : Measure Environment).real C)
      atTop (𝓝 ((π : Measure Environment).real C)) := by
  have hclopen := isClopen_of_mem_finiteArrowCylinders hC
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (BoundedContinuousFunction.indicator C hclopen)
  simpa only [BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one hclopen.1.measurableSet] using h

/-- The exact local-mixing gate between balancedness and both zero winding
conditions.  The mixing hypothesis concerns a fixed `C` and a changing global
winding event; it is not convergence on events varying with volume disguised
as fixed-cylinder convergence. -/
theorem tendsto_zeroWindingProbability_real_of_balanced_mixing
    {π : ProbabilityMeasure Environment}
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun k => (zeroWindingProbability k : Measure Environment).real C)
      atTop (𝓝 ((π : Measure Environment).real C)) := by
  have hCylim := tendsto_probability_real_of_mem_finiteArrowCylinders hbal hC
  have hprod := hCylim.mul hp
  have hinter : Tendsto (fun k =>
      balancedHorizontalPeriodIntersectionProbability k C) atTop
      (𝓝 ((π : Measure Environment).real C * p)) := by
    have hsum := (hmix C hC).add hprod
    simpa only [sub_add_cancel, zero_add] using hsum
  have hquot := hinter.div hp hp0
  change Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C /
    balancedHorizontalPeriodProbability k) atTop
    (𝓝 ((π : Measure Environment).real C * p / p)) at hquot
  have hquot' : Tendsto (fun k =>
      balancedHorizontalPeriodIntersectionProbability k C /
        balancedHorizontalPeriodProbability k) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
    convert hquot using 1
    rw [mul_div_cancel_right₀ _ hp0]
  exact Filter.Tendsto.congr
    (fun k => (zeroWindingProbability_real_apply k C).symm) hquot'

/-- Full weak-limit form of the conditional fixed-cylinder mixing gate. -/
theorem zeroWinding_tendsto_of_balanced_mixing
    (π : ProbabilityMeasure Environment)
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0)) :
    Tendsto zeroWindingProbability atTop (𝓝 π) := by
  apply zeroWinding_tendsto_of_finiteArrowCylinder_tendsto π
  intro C hC
  exact tendsto_zeroWindingProbability_real_of_balanced_mixing
    hbal hp hp0 hmix hC

/-- Combined DKKLM/DCHLRR reduction.  If the balanced full-plane limit is
known, the explicit winding-event mixing and positivity inputs identify the
both-zero-winding limit with it, and genuine finite zero-winding logarithmic
second-moment bounds then pass unchanged to that same full-plane law. -/
theorem log_height_variance_of_balanced_mixing
    {π : ProbabilityMeasure Environment}
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ k in atTop,
      C⁻¹ * logL1Distance x y ≤ zeroWindingHeightSecondMoment k x y ∧
        zeroWindingHeightSecondMoment k x y ≤ C * logL1Distance x y) :
    ∀ x y : Lattice,
      C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
        heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  have hz := zeroWinding_tendsto_of_balanced_mixing π hbal hp hp0 hmix
  have hz' : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 π) := by
    simpa only [Function.comp_id] using hz
  exact zeroWinding_log_height_variance_of_cluster strictMono_id hz' C hbounds

/-- Vanishing vertical period height, the full-plane cylinder event equivalent
to balancedness on an `n`-periodic lift. -/
def verticalPeriodZero (n : ℕ) : Set Environment :=
  {η | normalizedHeight η (0, (n : ℤ)) = 0}

lemma measurableSet_verticalPeriodZero (n : ℕ) :
    MeasurableSet (verticalPeriodZero n) := by
  exact measurableSet_eq_fun (continuous_normalizedHeight_int (0, (n : ℤ))).measurable
    measurable_const

lemma preimage_verticalPeriodZero (n : ℕ) [NeZero n] :
    (periodicLift : IceEnvironment n → Environment) ⁻¹' verticalPeriodZero n =
      {ω | Balanced ω} := by
  ext ω
  change normalizedHeight (periodicLift ω) (0, (n : ℤ)) = 0 ↔ Balanced ω
  exact (balanced_iff_vertical_period ω).symm

/-- The genuine balanced law is the genuine unconditioned torus law conditioned
on the vertical-period event. -/
theorem balancedFiniteVolumeMeasure_eq_cond_finiteVolumeMeasure
    (n : ℕ) [NeZero n] [Nonempty (BalancedEnvironment n)] :
    balancedFiniteVolumeMeasure n =
      (finiteVolumeMeasure n)[|verticalPeriodZero n] := by
  rw [balancedFiniteVolumeMeasure_eq_cond]
  unfold finiteVolumeMeasure
  rw [← preimage_verticalPeriodZero]
  exact map_cond_preimage (uniformMeasure n) periodicLift (verticalPeriodZero n)
    (measurable_periodicLift n) (measurableSet_verticalPeriodZero n)

/-- The actual unconditioned torus law on the positive even square of side
`2*(k+1)`.  This is only an extraction of the even square subsequence; no
claim is made about odd sizes or general rectangles. -/
noncomputable def evenTorusProbability (k : ℕ) : ProbabilityMeasure Environment :=
  ⟨finiteVolumeMeasure (2 * (k + 1)), inferInstance⟩

@[simp] lemma evenTorusProbability_toMeasure (k : ℕ) :
    (evenTorusProbability k : Measure Environment) =
      finiteVolumeMeasure (2 * (k + 1)) := rfl

/-- The even square law agrees with the original `torusProbability` indexing. -/
lemma evenTorusProbability_eq_torusProbability (k : ℕ) :
    evenTorusProbability k = torusProbability (2 * k + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  change finiteVolumeMeasure (2 * (k + 1)) = finiteVolumeMeasure (2 * k + 1 + 1)
  congr 2

/-- Balancedness is exactly conditioning of the actual positive-even torus law. -/
theorem balancedProbability_eq_cond_evenTorusProbability (k : ℕ) :
    (balancedProbability k : Measure Environment) =
      (evenTorusProbability k : Measure Environment)[|verticalPeriodZero (2 * (k + 1))] := by
  exact balancedFiniteVolumeMeasure_eq_cond_finiteVolumeMeasure (2 * (k + 1))

/-- Probability of balancedness under the actual even-square torus law. -/
noncomputable def evenTorusVerticalPeriodProbability (k : ℕ) : ℝ :=
  (evenTorusProbability k : Measure Environment).real
    (verticalPeriodZero (2 * (k + 1)))

/-- Its intersection with a full-plane event. -/
noncomputable def evenTorusVerticalPeriodIntersectionProbability
    (k : ℕ) (C : Set Environment) : ℝ :=
  (evenTorusProbability k : Measure Environment).real
    (verticalPeriodZero (2 * (k + 1)) ∩ C)

/-- Exact balanced-versus-unconditioned conditional-probability formula. -/
theorem balancedProbability_real_apply (k : ℕ) (C : Set Environment) :
    (balancedProbability k : Measure Environment).real C =
      evenTorusVerticalPeriodIntersectionProbability k C /
        evenTorusVerticalPeriodProbability k := by
  unfold evenTorusVerticalPeriodIntersectionProbability evenTorusVerticalPeriodProbability
  rw [balancedProbability_eq_cond_evenTorusProbability]
  simp only [Measure.real_def, ProbabilityTheory.cond_apply
    (measurableSet_verticalPeriodZero (2 * (k + 1))), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  ring

/-- Fixed-cylinder probability convergence under the vertical-period mixing
assumption. -/
theorem tendsto_balancedProbability_real_of_evenTorus_mixing
    {π : ProbabilityMeasure Environment}
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    {p : ℝ}
    (hp : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C -
        (evenTorusProbability k : Measure Environment).real C *
          evenTorusVerticalPeriodProbability k) atTop (𝓝 0))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun k => (balancedProbability k : Measure Environment).real C)
      atTop (𝓝 ((π : Measure Environment).real C)) := by
  have hCylim := tendsto_probability_real_of_mem_finiteArrowCylinders heven hC
  have hprod := hCylim.mul hp
  have hinter : Tendsto (fun k =>
      evenTorusVerticalPeriodIntersectionProbability k C) atTop
      (𝓝 ((π : Measure Environment).real C * p)) := by
    have hsum := (hmix C hC).add hprod
    simpa only [sub_add_cancel, zero_add] using hsum
  have hquot := hinter.div hp hp0
  change Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C /
    evenTorusVerticalPeriodProbability k) atTop
    (𝓝 ((π : Measure Environment).real C * p / p)) at hquot
  have hquot' : Tendsto (fun k =>
      evenTorusVerticalPeriodIntersectionProbability k C /
        evenTorusVerticalPeriodProbability k) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
    convert hquot using 1
    rw [mul_div_cancel_right₀ _ hp0]
  exact Filter.Tendsto.congr
    (fun k => (balancedProbability_real_apply k C).symm) hquot'

/-- The vertical fixed-cylinder mixing gate identifies the balanced and
unconditioned even-square full-plane limits. -/
theorem balanced_tendsto_of_evenTorus_mixing
    (π : ProbabilityMeasure Environment)
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    {p : ℝ}
    (hp : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C -
        (evenTorusProbability k : Measure Environment).real C *
          evenTorusVerticalPeriodProbability k) atTop (𝓝 0)) :
    Tendsto balancedProbability atTop (𝓝 π) := by
  apply balanced_tendsto_of_finiteArrowCylinder_tendsto π
  intro C hC
  exact tendsto_balancedProbability_real_of_evenTorus_mixing heven hp hp0 hmix hC

/-- Two-sector DKKLM/DCHLRR gate for the actual even-square uniform torus
sequence.  The two mixing premises and two nonzero limiting sector
probabilities remain explicit.  Under them, the unconditioned, balanced, and
both-zero-winding laws all have the same weak limit `π`, and DCHLRR-shaped
zero-winding bounds pass to `π`.  This theorem makes no assertion about odd
squares, arbitrary rectangles, or either missing probabilistic premise. -/
theorem log_height_variance_of_twoSector_mixing
    {π : ProbabilityMeasure Environment}
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    {q p : ℝ}
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 q))
    (hq0 : q ≠ 0)
    (hmixBalanced : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C -
        (evenTorusProbability k : Measure Environment).real C *
          evenTorusVerticalPeriodProbability k) atTop (𝓝 0))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmixZero : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ k in atTop,
      C⁻¹ * logL1Distance x y ≤ zeroWindingHeightSecondMoment k x y ∧
        zeroWindingHeightSecondMoment k x y ≤ C * logL1Distance x y) :
    Tendsto balancedProbability atTop (𝓝 π) ∧
      Tendsto zeroWindingProbability atTop (𝓝 π) ∧
      ∀ x y : Lattice,
        C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
          heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  have hbal := balanced_tendsto_of_evenTorus_mixing π heven hq hq0 hmixBalanced
  have hzero := zeroWinding_tendsto_of_balanced_mixing π hbal hp hp0 hmixZero
  have hlog := log_height_variance_of_balanced_mixing hbal hp hp0 hmixZero C hbounds
  exact ⟨hbal, hzero, hlog⟩


/-- The even-square subsequence inherits a full uniform-square weak limit. -/
theorem tendsto_evenTorusProbability
    {π : ProbabilityMeasure Environment}
    (hfull : Tendsto torusProbability atTop (𝓝 π)) :
    Tendsto evenTorusProbability atTop (𝓝 π) := by
  have hidx : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    omega
  have hcomp := hfull.comp hidx
  simpa only [Function.comp_def, ← evenTorusProbability_eq_torusProbability] using hcomp

/-- Source-level square-torus reduction: retain the genuine full uniform-square
DKKLM limit as an input, replace the unconditioned finite-volume height bounds
by finite both-zero-winding DCHLRR bounds, and expose precisely the two
fixed-cylinder winding-mixing/positivity inputs needed for the sector
comparisons. -/
theorem log_height_variance_of_fullTorusLimit_and_twoSector_mixing
    {π : ProbabilityMeasure Environment}
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    {q p : ℝ}
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 q))
    (hq0 : q ≠ 0)
    (hmixBalanced : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C -
        (evenTorusProbability k : Measure Environment).real C *
          evenTorusVerticalPeriodProbability k) atTop (𝓝 0))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmixZero : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ k in atTop,
      C⁻¹ * logL1Distance x y ≤ zeroWindingHeightSecondMoment k x y ∧
        zeroWindingHeightSecondMoment k x y ≤ C * logL1Distance x y) :
    Tendsto balancedProbability atTop (𝓝 π) ∧
      Tendsto zeroWindingProbability atTop (𝓝 π) ∧
      ∀ x y : Lattice,
        C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
          heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  exact log_height_variance_of_twoSector_mixing
    (tendsto_evenTorusProbability hfull) hq hq0 hmixBalanced hp hp0 hmixZero C hbounds

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.zeroWindingProbability_real_apply
#print axioms SquareIce.TorusLimit.tendsto_probability_real_of_mem_finiteArrowCylinders
#print axioms SquareIce.TorusLimit.tendsto_zeroWindingProbability_real_of_balanced_mixing
#print axioms SquareIce.TorusLimit.zeroWinding_tendsto_of_balanced_mixing
#print axioms SquareIce.TorusLimit.log_height_variance_of_balanced_mixing
#print axioms SquareIce.TorusLimit.preimage_verticalPeriodZero
#print axioms SquareIce.TorusLimit.balancedFiniteVolumeMeasure_eq_cond_finiteVolumeMeasure
#print axioms SquareIce.TorusLimit.evenTorusProbability_eq_torusProbability
#print axioms SquareIce.TorusLimit.balancedProbability_real_apply
#print axioms SquareIce.TorusLimit.tendsto_balancedProbability_real_of_evenTorus_mixing
#print axioms SquareIce.TorusLimit.balanced_tendsto_of_evenTorus_mixing
#print axioms SquareIce.TorusLimit.log_height_variance_of_twoSector_mixing
#print axioms SquareIce.TorusLimit.tendsto_evenTorusProbability
#print axioms SquareIce.TorusLimit.log_height_variance_of_fullTorusLimit_and_twoSector_mixing
