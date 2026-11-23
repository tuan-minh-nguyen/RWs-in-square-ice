import SquareIce.Components.Cutoff
import SquareIce.Probability.QuenchedJ1Statement

/-!
# The physical squared cutoff on the finite geometry/sign law

This module identifies the variance of the literal component cutoff with its
nonnegative component energy.  The probability space is the actual finite
product of the supplied geometry law and independent uniform Boolean signs;
no replacement height field or stationary Gaussian model is introduced.

The resulting square root can be passed to `paperSpatialScale`.  Constructing
the full-plane square-ice geometry law and proving its logarithmic variance
bounds remain separate Gibbs/DKKLM/DCHLRR inputs.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace SquareIce.Components

noncomputable section

variable {ι A V Ω : Type*}

namespace Geometry

variable [PseudoMetricSpace A]
variable [Fintype ι] [DecidableEq ι]

local instance : MeasurableSpace (ι → Bool) := ⊤

/-- The independent uniform sign law, as a probability measure on the discrete
finite product space. -/
noncomputable def signMeasure : Measure (ι → Bool) :=
  (PMF.uniformOfFintype (ι → Bool)).toMeasure

/-- Integration over the uniform sign law is the finite expectation used in
`Cutoff.lean`. -/
lemma integral_signMeasure (f : (ι → Bool) → ℝ) :
    (∫ ε, f ε ∂(signMeasure (ι := ι))) = (𝔼 ε : ι → Bool, f ε) := by
  rw [signMeasure, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ε hε
  ring

variable (G : Geometry ι A V)

/-- The cutoff has integral zero under the literal independent sign law. -/
lemma integral_cutoff (L : ℝ) (x : V) :
    (∫ ε, G.cutoff L x ε ∂(signMeasure (ι := ι))) = 0 := by
  rw [integral_signMeasure]
  exact G.expect_cutoff_zero L x

/-- The literal probabilistic variance of `h_{≤L}` is its conditional second
moment. -/
theorem variance_cutoff (L : ℝ) (x : V) :
    variance (G.cutoff L x) (signMeasure (ι := ι)) =
      (𝔼 ε : ι → Bool, (G.cutoff L x ε) ^ 2) := by
  rw [variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable
    (G.integral_cutoff L x), integral_signMeasure]

/-- Exact component-energy formula for the cutoff variance. -/
theorem variance_cutoff_eq_energy (L : ℝ) (x : V) :
    variance (G.cutoff L x) (signMeasure (ι := ι)) =
      ∑ c ∈ G.cutoffComponents L, ((G.potential c x : ℝ) ^ 2) := by
  rw [G.variance_cutoff]
  simpa only [pow_two] using G.expect_cutoff_mul L x x

/-- Radius monotonicity of the exact cutoff variance. -/
theorem variance_cutoff_mono {R L : ℝ} (hRL : R ≤ L) (x : V) :
    variance (G.cutoff R x) (signMeasure (ι := ι)) ≤
      variance (G.cutoff L x) (signMeasure (ι := ι)) := by
  rw [G.variance_cutoff_eq_energy, G.variance_cutoff_eq_energy]
  apply Finset.sum_le_sum_of_subset_of_nonneg (G.cutoffComponents_subset hRL)
  intro c hcL hcR
  positivity

end Geometry

namespace FiniteGeometryLaw

variable [PseudoMetricSpace A] {Ω : Type*} [Fintype Ω]
variable [Fintype ι] [DecidableEq ι]
variable (Λ : FiniteGeometryLaw ι A V Ω)

/-- Point mass of the supplied finite geometry law times the independent
uniform component-sign mass. -/
noncomputable def jointMass (z : Ω × (ι → Bool)) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ.weight z.1) * (PMF.uniformOfFintype (ι → Bool)) z.2

lemma sum_jointMass : ∑ z, Λ.jointMass z = 1 := by
  rw [Fintype.sum_prod_type]
  have hsign : ∑ ε : ι → Bool, (PMF.uniformOfFintype (ι → Bool)) ε = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact PMF.tsum_coe _
  calc
    ∑ ω, ∑ ε, Λ.jointMass (ω, ε) =
        ∑ ω, ENNReal.ofReal (Λ.weight ω) *
          (∑ ε : ι → Bool, (PMF.uniformOfFintype (ι → Bool)) ε) := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [Finset.mul_sum]
      rfl
    _ = ∑ ω, ENNReal.ofReal (Λ.weight ω) := by simp only [hsign, mul_one]
    _ = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => Λ.weight_nonneg ω),
        Λ.weight_sum, ENNReal.ofReal_one]

/-- The actual finite probability space underlying `FiniteGeometryLaw.expect`. -/
noncomputable def jointPMF : PMF (Ω × (ι → Bool)) :=
  PMF.ofFintype Λ.jointMass Λ.sum_jointMass

local instance : MeasurableSpace (Ω × (ι → Bool)) := ⊤

lemma uniformSign_sum_toReal_mul (f : (ι → Bool) → ℝ) :
    (∑ ε, ((PMF.uniformOfFintype (ι → Bool)) ε).toReal * f ε) =
      (𝔼 ε : ι → Bool, f ε) := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ε hε
  ring

/-- Bochner integration against the joint PMF is exactly the existing finite
geometry/sign expectation. -/
theorem integral_jointPMF (f : Ω × (ι → Bool) → ℝ) :
    (∫ z, f z ∂Λ.jointPMF.toMeasure) =
      Λ.expect (fun ω ε => f (ω, ε)) := by
  rw [jointPMF, PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, jointMass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Λ.weight_nonneg _), smul_eq_mul]
  rw [Fintype.sum_prod_type]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_congr rfl
  intro ω hω
  change (∑ ε, Λ.weight ω * ((PMF.uniformOfFintype (ι → Bool)) ε).toReal *
      f (ω, ε)) = Λ.weight ω * (𝔼 ε : ι → Bool, f (ω, ε))
  calc
    _ = Λ.weight ω * (∑ ε, ((PMF.uniformOfFintype (ι → Bool)) ε).toReal *
        f (ω, ε)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ε hε
      ring
    _ = _ := by rw [uniformSign_sum_toReal_mul]

/-- Additivity of the existing finite geometry/sign expectation. -/
lemma expect_add (f g : ∀ _ : Ω, (ι → Bool) → ℝ) :
    Λ.expect (fun ω ε => f ω ε + g ω ε) = Λ.expect f + Λ.expect g := by
  unfold FiniteGeometryLaw.expect
  simp_rw [Finset.expect_add_distrib Finset.univ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

/-- Scalar multiplication commutes with the existing finite expectation. -/
lemma expect_const_mul (c : ℝ) (f : ∀ _ : Ω, (ι → Bool) → ℝ) :
    Λ.expect (fun ω ε => c * f ω ε) = c * Λ.expect f := by
  unfold FiniteGeometryLaw.expect
  simp_rw [← Finset.mul_expect]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

/-- Joint integral of the physical cutoff height is zero. -/
theorem integral_joint_cutoff (L : ℝ) (x : V) :
    (∫ z, (Λ.geometry z.1).cutoff L x z.2 ∂Λ.jointPMF.toMeasure) = 0 := by
  rw [Λ.integral_jointPMF]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [(Λ.geometry ω).expect_cutoff_zero, mul_zero]

/-- Every radius-band field is centered under the same joint law. -/
theorem integral_joint_signedField (I : Set ℝ) (x : V) :
    (∫ z, (Λ.geometry z.1).signedField I x z.2 ∂Λ.jointPMF.toMeasure) = 0 := by
  rw [Λ.integral_jointPMF]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [(Λ.geometry ω).expect_signedField_zero, mul_zero]

/-- The physical squared cutoff is the literal variance on the supplied finite
geometry/sign probability space. -/
noncomputable def cutoffVariance (L : ℝ) (x : V) : ℝ :=
  variance (fun z : Ω × (ι → Bool) => (Λ.geometry z.1).cutoff L x z.2)
    Λ.jointPMF.toMeasure

/-- The physical squared cutoff equals the existing joint second moment, not an
additional independent outer expectation. -/
theorem cutoffVariance_eq_expect_sq (L : ℝ) (x : V) :
    Λ.cutoffVariance L x =
      Λ.expect (fun ω ε => ((Λ.geometry ω).cutoff L x ε) ^ 2) := by
  unfold cutoffVariance
  rw [variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable
    (Λ.integral_joint_cutoff L x), Λ.integral_jointPMF]

/-- The literal variance of a signed radius-band field. -/
noncomputable def signedFieldVariance (I : Set ℝ) (x : V) : ℝ :=
  variance (fun z : Ω × (ι → Bool) => (Λ.geometry z.1).signedField I x z.2)
    Λ.jointPMF.toMeasure

theorem signedFieldVariance_eq_expect_sq (I : Set ℝ) (x : V) :
    Λ.signedFieldVariance I x =
      Λ.expect (fun ω ε => ((Λ.geometry ω).signedField I x ε) ^ 2) := by
  unfold signedFieldVariance
  rw [variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable
    (Λ.integral_joint_signedField I x), Λ.integral_jointPMF]

/-- Conditional sign independence makes the lower cutoff and the disjoint open-
closed radius shell orthogonal, including after the supplied geometry average. -/
theorem expect_cutoff_mul_signedField (R L : ℝ) (x y : V) :
    Λ.expect (fun ω ε => (Λ.geometry ω).cutoff R x ε *
      (Λ.geometry ω).signedField (Set.Ioc R L) y ε) = 0 := by
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [show (𝔼 ε : ι → Bool, (Λ.geometry ω).cutoff R x ε *
      (Λ.geometry ω).signedField (Set.Ioc R L) y ε) = 0 from ?_]
  · exact mul_zero _
  have hdis : Disjoint (Set.Icc 1 R) (Set.Ioc R L) := by
    apply Set.disjoint_left.mpr
    intro r hr1 hr2
    exact (not_lt_of_ge hr1.2) hr2.1
  have h := (Λ.geometry ω).expect_disjoint_signedField_observable_mul
    hdis x y (fun z => z) (fun z => z)
  simp only [(Λ.geometry ω).expect_signedField_zero, mul_zero] at h
  exact h

/-- Exact variance decomposition across `h_{≤L}=h_{≤R}+ψ_{R,L}`. -/
theorem cutoffVariance_add_signedFieldVariance {R L : ℝ} (hRL : R ≤ L) (x : V) :
    Λ.cutoffVariance L x = Λ.cutoffVariance R x +
      Λ.signedFieldVariance (Set.Ioc R L) x := by
  rw [Λ.cutoffVariance_eq_expect_sq, Λ.cutoffVariance_eq_expect_sq,
    Λ.signedFieldVariance_eq_expect_sq]
  calc
    Λ.expect (fun ω ε => ((Λ.geometry ω).cutoff L x ε) ^ 2) =
        Λ.expect (fun ω ε => ((Λ.geometry ω).cutoff R x ε) ^ 2 +
          ((Λ.geometry ω).signedField (Set.Ioc R L) x ε) ^ 2 +
          2 * ((Λ.geometry ω).cutoff R x ε *
            (Λ.geometry ω).signedField (Set.Ioc R L) x ε)) := by
      unfold FiniteGeometryLaw.expect
      apply Finset.sum_congr rfl
      intro ω hω
      congr 1
      apply Finset.expect_congr rfl
      intro ε hε
      have hcut : (Λ.geometry ω).cutoff L x ε =
          (Λ.geometry ω).cutoff R x ε +
            (Λ.geometry ω).signedField (Set.Ioc R L) x ε := by
        have h := (Λ.geometry ω).cutoff_sub_cutoff hRL x ε
        linarith
      dsimp only
      rw [hcut]
      ring
    _ = Λ.expect (fun ω ε => ((Λ.geometry ω).cutoff R x ε) ^ 2) +
        Λ.expect (fun ω ε => ((Λ.geometry ω).signedField (Set.Ioc R L) x ε) ^ 2) +
        2 * Λ.expect (fun ω ε => (Λ.geometry ω).cutoff R x ε *
          (Λ.geometry ω).signedField (Set.Ioc R L) x ε) := by
      rw [Λ.expect_add, Λ.expect_add, Λ.expect_const_mul]
    _ = _ := by rw [Λ.expect_cutoff_mul_signedField, mul_zero, add_zero]

/-- Exact weighted component-energy formula for the physical squared cutoff. -/
theorem cutoffVariance_eq_weighted_energy (L : ℝ) (x : V) :
    Λ.cutoffVariance L x =
      ∑ ω, Λ.weight ω *
        (∑ c ∈ (Λ.geometry ω).cutoffComponents L,
          (((Λ.geometry ω).potential c x : ℝ) ^ 2)) := by
  rw [Λ.cutoffVariance_eq_expect_sq]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_congr rfl
  intro ω hω
  congr 1
  exact (Λ.geometry ω).variance_cutoff L x |>.symm.trans
    ((Λ.geometry ω).variance_cutoff_eq_energy L x)

/-- Radius monotonicity after averaging over the supplied geometry law. -/
theorem cutoffVariance_mono {R L : ℝ} (hRL : R ≤ L) (x : V) :
    Λ.cutoffVariance R x ≤ Λ.cutoffVariance L x := by
  rw [Λ.cutoffVariance_eq_weighted_energy, Λ.cutoffVariance_eq_weighted_energy]
  apply Finset.sum_le_sum
  intro ω hω
  apply mul_le_mul_of_nonneg_left _ (Λ.weight_nonneg ω)
  apply Finset.sum_le_sum_of_subset_of_nonneg
    ((Λ.geometry ω).cutoffComponents_subset hRL)
  intro c hcL hcR
  positivity

/-- The nonnegative amplitude whose square is the physical cutoff variance. -/
noncomputable def physicalSbar (x : V) (r : ℝ) : ℝ :=
  Real.sqrt (Λ.cutoffVariance r x)

@[simp] theorem physicalSbar_sq (x : V) (r : ℝ) :
    Λ.physicalSbar x r ^ 2 = Λ.cutoffVariance r x := by
  exact Real.sq_sqrt (variance_nonneg _ _)

/-- The original QIP normalization, evaluated at the physical cutoff amplitude,
retains both square roots and the radius `sqrt T` exactly. -/
theorem paperSpatialScale_physicalSbar (x : V) (T : ℝ≥0) :
    FullPlaneWalk.QuenchedJ1.paperSpatialScale (Λ.physicalSbar x) T =
      Real.sqrt (T : ℝ) *
        Real.sqrt (Real.sqrt (Λ.cutoffVariance (Real.sqrt (T : ℝ)) x)) := by
  rw [FullPlaneWalk.QuenchedJ1.paperSpatialScale_eq,
    Real.sqrt_mul (by positivity : 0 ≤ (T : ℝ))]
  rfl

end FiniteGeometryLaw

end
end SquareIce.Components
