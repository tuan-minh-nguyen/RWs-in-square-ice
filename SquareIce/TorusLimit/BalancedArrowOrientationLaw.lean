import SquareIce.TorusLimit.ZeroWindingDihedralInvariance
import SquareIce.TorusLimit.BalancedWeakLimit

/-!
# Exact arrow-orientation marginals and balanced covariance projections

Global arrow reversal determines each one-arrow marginal completely.  For two
arrows it determines the joint law up to their single covariance parameter.
This file proves the corresponding identities for every real test function,
including the extremal covariance cases, and specializes them to the actual
unconditioned, balanced, and both-zero-winding torus laws and their full-plane
weak cluster points.

The balanced sector is *not* asserted to be transpose invariant.  Its separate
zero-winding condition is used instead to prove exact column covariance sums.
No independence, component fair-sign law, Gibbs uniqueness, or DKKLM tail is
assumed.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

private lemma real_univ {μ : Measure Environment} [IsProbabilityMeasure μ] :
    μ.real Set.univ = 1 := by simp

/-- Every real test function of one arrow is integrable under a finite measure:
its range on environment space is contained in the two values at `1` and `-1`. -/
lemma integrable_arrow_test {μ : Measure Environment} [IsFiniteMeasure μ]
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    Integrable (fun ω => F (arrow i ω x)) μ := by
  apply Integrable.of_bound
    (Measurable.of_discrete.comp (measurable_arrow i x)).aestronglyMeasurable
    (max ‖F 1‖ ‖F (-1)‖)
  filter_upwards [] with ω
  change ‖F (arrow i ω x)‖ ≤ max ‖F 1‖ ‖F (-1)‖
  rcases arrow_pm i ω x with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Every real test function of two arrows is integrable under a finite measure. -/
lemma integrable_arrow_test₂ {μ : Measure Environment} [IsFiniteMeasure μ]
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    Integrable (fun ω => F (arrow i ω x) (arrow j ω y)) μ := by
  let G : ℤ × ℤ → ℝ := fun z => F z.1 z.2
  have hmeas : Measurable (fun ω => F (arrow i ω x) (arrow j ω y)) := by
    exact (Measurable.of_discrete (f := fun z : ℤ × ℤ => F z.1 z.2)).comp
      ((measurable_arrow i x).prodMk (measurable_arrow j y))
  apply Integrable.of_bound hmeas.aestronglyMeasurable
    (max (max ‖F 1 1‖ ‖F 1 (-1)‖) (max ‖F (-1) 1‖ ‖F (-1) (-1)‖))
  filter_upwards [] with ω
  rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
    rw [hi, hj]
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Complete one-arrow marginal under reversal.**  Since the arrow takes only
`±1`, this identity for every real test function determines its law; in
particular it is not merely a centering statement. -/
theorem integral_arrow_test_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂μ) = (F 1 + F (-1)) / 2 := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := InfiniteVolume.reverseEquiv) hrev (fun ω => F (arrow i ω x))
  simp only [InfiniteVolume.reverseEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    arrow_reverse] at hcomp
  have hi := integrable_arrow_test (μ := μ) i x F
  have hneg : Integrable (fun ω => F (-arrow i ω x)) μ := by
    simpa only [Function.comp_apply] using
      integrable_arrow_test (μ := μ) i x (fun z => F (-z))
  have hsum : (∫ ω, F (arrow i ω x) ∂μ) + (∫ ω, F (arrow i ω x) ∂μ) =
      F 1 + F (-1) := by
    calc
      (∫ ω, F (arrow i ω x) ∂μ) + (∫ ω, F (arrow i ω x) ∂μ) =
          (∫ ω, F (arrow i ω x) ∂μ) + ∫ ω, F (-arrow i ω x) ∂μ := by rw [hcomp]
      _ = ∫ ω, (F (arrow i ω x) + F (-arrow i ω x)) ∂μ :=
        (integral_add hi hneg).symm
      _ = ∫ _ω, (F 1 + F (-1)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rcases arrow_pm i ω x with h | h
        · simp [h]
        · simp [h, add_comm]
      _ = F 1 + F (-1) := by simp
  linarith

/-- Reversal centers every literal full-plane arrow evaluation. -/
theorem integral_arrow_eq_zero_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i : Axis) (x : Lattice) :
    (∫ ω, (arrow i ω x : ℝ) ∂μ) = 0 := by
  simpa using integral_arrow_test_of_reversal hrev i x (fun z : ℤ => (z : ℝ))

/-- The uncentered second moment of every literal arrow evaluation is one. -/
theorem integral_arrow_sq_eq_one_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i : Axis) (x : Lattice) :
    (∫ ω, (arrow i ω x : ℝ) ^ 2 ∂μ) = 1 := by
  have h := integral_arrow_test_of_reversal hrev i x (fun z : ℤ => (z : ℝ) ^ 2)
  norm_num at h
  exact h

/-- The actual covariance of two oriented arrows.  Reversal centering makes
this also the centered covariance whenever `μ` is reversal invariant. -/
noncomputable def arrowCovariance (μ : Measure Environment)
    (i j : Axis) (x y : Lattice) : ℝ :=
  ∫ ω, (arrow i ω x : ℝ) * (arrow j ω y : ℝ) ∂μ

lemma integrable_arrowCovariance_integrand {μ : Measure Environment}
    [IsFiniteMeasure μ] (i j : Axis) (x y : Lattice) :
    Integrable (fun ω => (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) μ := by
  have hm : Measurable (fun ω => (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) := by
    exact ((Int.cast_continuous.measurable.comp (measurable_arrow i x)).mul
      (Int.cast_continuous.measurable.comp (measurable_arrow j y)))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [] with ω
  rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
    simp [hi, hj]

@[simp] lemma arrowCovariance_self {μ : Measure Environment}
    [IsProbabilityMeasure μ] (i : Axis) (x : Lattice) :
    arrowCovariance μ i i x x = 1 := by
  unfold arrowCovariance
  calc
    (∫ ω, (arrow i ω x : ℝ) * (arrow i ω x : ℝ) ∂μ) =
        ∫ _ω, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rcases arrow_pm i ω x with h | h <;> simp [h]
    _ = 1 := by simp

/-- **Complete two-arrow marginal under reversal.**  The constant and `ab`
Fourier characters are the only even characters on the `±1` pair.  Thus all
four joint probabilities, and every test-function expectation, are determined
by `arrowCovariance`; independence is neither used nor concluded. -/
theorem integral_arrow_test₂_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂μ) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance μ i j x y := by
  let A : ℝ := (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4
  let C : ℝ := (F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4
  have hF := integrable_arrow_test₂ (μ := μ) i j x y F
  have hFneg : Integrable
      (fun ω => F (-arrow i ω x) (-arrow j ω y)) μ := by
    simpa only [Function.comp_apply] using
      integrable_arrow_test₂ (μ := μ) i j x y (fun u v => F (-u) (-v))
  have hcomp := MeasurePreserving.integral_comp'
    (f := InfiniteVolume.reverseEquiv) hrev
    (fun ω => F (arrow i ω x) (arrow j ω y))
  simp only [InfiniteVolume.reverseEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    arrow_reverse] at hcomp
  have hhalf :
      (∫ ω, (F (arrow i ω x) (arrow j ω y) +
        F (-arrow i ω x) (-arrow j ω y)) / 2 ∂μ) =
      (∫ ω, F (arrow i ω x) (arrow j ω y) ∂μ) := by
    rw [integral_div, integral_add hF hFneg, hcomp]
    ring
  calc
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂μ) =
        ∫ ω, (F (arrow i ω x) (arrow j ω y) +
          F (-arrow i ω x) (-arrow j ω y)) / 2 ∂μ := hhalf.symm
    _ = ∫ ω, (A + C * ((arrow i ω x : ℝ) * (arrow j ω y : ℝ))) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
        simp only [hi, hj, Int.cast_one, Int.cast_neg, neg_neg]
      all_goals dsimp [A, C]; ring
    _ = A + C * arrowCovariance μ i j x y := by
      rw [integral_add (integrable_const A)
        ((integrable_arrowCovariance_integrand (μ := μ) i j x y).const_mul C),
        integral_const_mul]
      simp only [integral_const, real_univ, one_smul, arrowCovariance]
    _ = _ := rfl

/-- The probability weight on equal orientations, written as the integral of
its exact real indicator, is `(1 + C) / 2`. -/
theorem integral_arrow_same_indicator_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i j : Axis) (x y : Lattice) :
    (∫ ω, (if arrow i ω x = arrow j ω y then (1 : ℝ) else 0) ∂μ) =
      (1 + arrowCovariance μ i j x y) / 2 := by
  have h := integral_arrow_test₂_of_reversal hrev i j x y
    (fun u v => if u = v then (1 : ℝ) else 0)
  norm_num at h
  convert h using 1
  ring

/-- The complementary opposite-orientation weight is `(1 - C) / 2`. -/
theorem integral_arrow_opposite_indicator_of_reversal {μ : Measure Environment}
    [IsProbabilityMeasure μ]
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (i j : Axis) (x y : Lattice) :
    (∫ ω, (if arrow i ω x = arrow j ω y then (0 : ℝ) else 1) ∂μ) =
      (1 - arrowCovariance μ i j x y) / 2 := by
  have h := integral_arrow_test₂_of_reversal hrev i j x y
    (fun u v => if u ≠ v then (1 : ℝ) else 0)
  norm_num at h
  convert h using 1
  ring

/-- The covariance parameter lies in `[-1,1]`, with no Cauchy--Schwarz or
finite-volume integrability hypothesis left implicit. -/
theorem arrowCovariance_bounds {μ : Measure Environment}
    [IsProbabilityMeasure μ] (i j : Axis) (x y : Lattice) :
    -1 ≤ arrowCovariance μ i j x y ∧ arrowCovariance μ i j x y ≤ 1 := by
  have hp := integrable_arrowCovariance_integrand (μ := μ) i j x y
  constructor
  · have hn : (0 : ℝ) ≤ ∫ ω, (1 + (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) ∂μ := by
      apply integral_nonneg
      intro ω
      rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
        norm_num [hi, hj]
    rw [integral_add (integrable_const 1) hp] at hn
    simp only [integral_const, real_univ, one_smul] at hn
    unfold arrowCovariance
    linarith
  · have hn : (0 : ℝ) ≤ ∫ ω, (1 - (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) ∂μ := by
      apply integral_nonneg
      intro ω
      rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
        norm_num [hi, hj]
    rw [integral_sub (integrable_const 1) hp] at hn
    simp only [integral_const, real_univ, one_smul] at hn
    unfold arrowCovariance
    linarith

/-- At covariance `1`, two arrows are almost surely equal. -/
theorem ae_arrow_eq_of_covariance_eq_one {μ : Measure Environment}
    [IsProbabilityMeasure μ] (i j : Axis) (x y : Lattice)
    (hc : arrowCovariance μ i j x y = 1) :
    (fun ω => arrow i ω x) =ᵐ[μ] (fun ω => arrow j ω y) := by
  have hnonneg : 0 ≤ fun ω => ((arrow i ω x : ℝ) - (arrow j ω y : ℝ)) ^ 2 := by
    intro ω
    positivity
  have hmeas : Measurable (fun ω => ((arrow i ω x : ℝ) - (arrow j ω y : ℝ)) ^ 2) :=
    (((Int.cast_continuous.measurable.comp (measurable_arrow i x)).sub
      (Int.cast_continuous.measurable.comp (measurable_arrow j y))).pow_const 2)
  have hint : Integrable (fun ω => ((arrow i ω x : ℝ) - (arrow j ω y : ℝ)) ^ 2) μ := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 4
    filter_upwards [] with ω
    rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
      norm_num [hi, hj]
  have hintegral : (∫ ω, ((arrow i ω x : ℝ) - (arrow j ω y : ℝ)) ^ 2 ∂μ) = 0 := by
    calc
      (∫ ω, ((arrow i ω x : ℝ) - (arrow j ω y : ℝ)) ^ 2 ∂μ) =
          ∫ ω, 2 * (1 - (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
          norm_num [hi, hj]
      _ = 0 := by
        rw [integral_const_mul, integral_sub (integrable_const 1)
          (integrable_arrowCovariance_integrand (μ := μ) i j x y)]
        simp only [integral_const, real_univ, one_smul]
        change 2 * (1 - arrowCovariance μ i j x y) = 0
        rw [hc]
        ring
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).1 hintegral
  filter_upwards [hae] with ω hω
  have hs : (arrow i ω x : ℝ) - (arrow j ω y : ℝ) = 0 :=
    (sq_eq_zero_iff).1 (by simpa using hω)
  exact_mod_cast sub_eq_zero.mp hs

/-- At covariance `-1`, two arrows are almost surely opposite. -/
theorem ae_arrow_eq_neg_of_covariance_eq_neg_one {μ : Measure Environment}
    [IsProbabilityMeasure μ] (i j : Axis) (x y : Lattice)
    (hc : arrowCovariance μ i j x y = -1) :
    (fun ω => arrow i ω x) =ᵐ[μ] (fun ω => -arrow j ω y) := by
  have hnonneg : 0 ≤ fun ω => ((arrow i ω x : ℝ) + (arrow j ω y : ℝ)) ^ 2 := by
    intro ω
    positivity
  have hmeas : Measurable (fun ω => ((arrow i ω x : ℝ) + (arrow j ω y : ℝ)) ^ 2) :=
    (((Int.cast_continuous.measurable.comp (measurable_arrow i x)).add
      (Int.cast_continuous.measurable.comp (measurable_arrow j y))).pow_const 2)
  have hint : Integrable (fun ω => ((arrow i ω x : ℝ) + (arrow j ω y : ℝ)) ^ 2) μ := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 4
    filter_upwards [] with ω
    rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
      norm_num [hi, hj]
  have hintegral : (∫ ω, ((arrow i ω x : ℝ) + (arrow j ω y : ℝ)) ^ 2 ∂μ) = 0 := by
    calc
      (∫ ω, ((arrow i ω x : ℝ) + (arrow j ω y : ℝ)) ^ 2 ∂μ) =
          ∫ ω, 2 * (1 + (arrow i ω x : ℝ) * (arrow j ω y : ℝ)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rcases arrow_pm i ω x with hi | hi <;> rcases arrow_pm j ω y with hj | hj <;>
          norm_num [hi, hj]
      _ = 0 := by
        rw [integral_const_mul, integral_add (integrable_const 1)
          (integrable_arrowCovariance_integrand (μ := μ) i j x y)]
        simp only [integral_const, real_univ, one_smul]
        change 2 * (1 + arrowCovariance μ i j x y) = 0
        rw [hc]
        ring
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).1 hintegral
  filter_upwards [hae] with ω hω
  have hs : (arrow i ω x : ℝ) + (arrow j ω y : ℝ) = 0 :=
    (sq_eq_zero_iff).1 (by simpa using hω)
  have hs' : (arrow i ω x : ℝ) = (-arrow j ω y : ℝ) := by linarith
  exact_mod_cast hs'


/-- Transposition intertwines literal arrows with axis and point transposition. -/
@[simp] lemma arrow_transposeEnvironment (i : Axis) (x : Lattice)
    (ω : Environment) :
    arrow i (transposeEnvironment ω) x =
      arrow (axisSwap i) ω (swapPoint x) := by
  fin_cases i <;> rfl

/-- Exact covariance transport under an arbitrary spatial translation. -/
theorem arrowCovariance_translate {μ ν : Measure Environment} {z : Lattice}
    (hstat : MeasurePreserving (translate z) μ ν)
    (i j : Axis) (x y : Lattice) :
    arrowCovariance μ i j (x + z) (y + z) =
      arrowCovariance ν i j x y := by
  unfold arrowCovariance
  have hcomp := MeasurePreserving.integral_comp'
    (f := InfiniteVolume.translateEquiv z) hstat
    (fun ω : Environment => (arrow i ω x : ℝ) * (arrow j ω y : ℝ))
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [InfiniteVolume.translateEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    arrow_translate]

/-- Exact covariance transport under lattice transposition. -/
theorem arrowCovariance_transpose {μ ν : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ ν)
    (i j : Axis) (x y : Lattice) :
    arrowCovariance μ i j x y =
      arrowCovariance ν (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) := by
  unfold arrowCovariance
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htrans
    (fun ω : Environment =>
      (arrow (axisSwap i) ω (swapPoint x) : ℝ) *
        (arrow (axisSwap j) ω (swapPoint y) : ℝ))
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [CelisoSymmetry.transposeMeasurableEquiv, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, arrow_transposeEnvironment, axisSwap_axisSwap, swapPoint]

/-- Reversal as a measure-preserving map for the genuine balanced torus lift. -/
lemma measurePreserving_reverse_balancedFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    MeasurePreserving SquareIce.reverse (balancedFiniteVolumeMeasure n)
      (balancedFiniteVolumeMeasure n) :=
  ⟨InfiniteVolume.measurable_reverse, balancedFiniteVolumeMeasure_reverse n⟩

/-- Reversal as a measure-preserving map for the genuine zero-winding lift. -/
lemma measurePreserving_reverse_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    MeasurePreserving SquareIce.reverse (zeroWindingFiniteVolumeMeasure n)
      (zeroWindingFiniteVolumeMeasure n) :=
  ⟨InfiniteVolume.measurable_reverse, zeroWindingFiniteVolumeMeasure_reverse n⟩

/-- Complete one-arrow law on every actual unconditioned finite torus. -/
theorem integral_arrow_test_finiteVolume (n : ℕ) [NeZero n]
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂finiteVolumeMeasure n) = (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) i x F

/-- Complete covariance-parameterized two-arrow law on every actual
unconditioned finite torus. -/
theorem integral_arrow_test₂_finiteVolume (n : ℕ) [NeZero n]
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂finiteVolumeMeasure n) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (finiteVolumeMeasure n) i j x y :=
  integral_arrow_test₂_of_reversal
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) i j x y F

/-- Complete one-arrow law on every actual balanced finite torus. -/
theorem integral_arrow_test_balancedFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂balancedFiniteVolumeMeasure n) =
      (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal
    (measurePreserving_reverse_balancedFiniteVolume n) i x F

/-- Complete two-arrow law on every actual balanced finite torus. -/
theorem integral_arrow_test₂_balancedFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)]
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂balancedFiniteVolumeMeasure n) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (balancedFiniteVolumeMeasure n) i j x y :=
  integral_arrow_test₂_of_reversal
    (measurePreserving_reverse_balancedFiniteVolume n) i j x y F

/-- Complete one-arrow law on every actual both-zero-winding finite torus. -/
theorem integral_arrow_test_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂zeroWindingFiniteVolumeMeasure n) =
      (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal
    (measurePreserving_reverse_zeroWindingFiniteVolume n) i x F

/-- Complete two-arrow law on every actual both-zero-winding finite torus. -/
theorem integral_arrow_test₂_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂zeroWindingFiniteVolumeMeasure n) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (zeroWindingFiniteVolumeMeasure n) i j x y :=
  integral_arrow_test₂_of_reversal
    (measurePreserving_reverse_zeroWindingFiniteVolume n) i j x y F

/-- Complete one-arrow law at every unconditioned full-plane torus cluster. -/
theorem integral_arrow_test_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π))
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂(π : Measure Environment)) = (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal (measurePreserving_reverse_of_torus_cluster hlim) i x F

/-- Complete two-arrow law at every unconditioned full-plane torus cluster. -/
theorem integral_arrow_test₂_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π))
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂(π : Measure Environment)) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (π : Measure Environment) i j x y :=
  integral_arrow_test₂_of_reversal
    (measurePreserving_reverse_of_torus_cluster hlim) i j x y F

/-- Complete one-arrow law at every balanced full-plane torus cluster. -/
theorem integral_arrow_test_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂(π : Measure Environment)) = (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal
    (measurePreserving_reverse_of_balanced_cluster hlim) i x F

/-- Complete two-arrow law at every balanced full-plane torus cluster. -/
theorem integral_arrow_test₂_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂(π : Measure Environment)) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (π : Measure Environment) i j x y :=
  integral_arrow_test₂_of_reversal
    (measurePreserving_reverse_of_balanced_cluster hlim) i j x y F

/-- Complete one-arrow law at every zero-winding full-plane torus cluster. -/
theorem integral_arrow_test_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (i : Axis) (x : Lattice) (F : ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) ∂(π : Measure Environment)) = (F 1 + F (-1)) / 2 :=
  integral_arrow_test_of_reversal
    (measurePreserving_reverse_of_zeroWinding_cluster hlim) i x F

/-- Complete two-arrow law at every zero-winding full-plane torus cluster. -/
theorem integral_arrow_test₂_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (i j : Axis) (x y : Lattice) (F : ℤ → ℤ → ℝ) :
    (∫ ω, F (arrow i ω x) (arrow j ω y) ∂(π : Measure Environment)) =
      (F 1 1 + F 1 (-1) + F (-1) 1 + F (-1) (-1)) / 4 +
      ((F 1 1 - F 1 (-1) - F (-1) 1 + F (-1) (-1)) / 4) *
        arrowCovariance (π : Measure Environment) i j x y :=
  integral_arrow_test₂_of_reversal
    (measurePreserving_reverse_of_zeroWinding_cluster hlim) i j x y F

/-- Translation stationarity makes the literal arrow covariance depend only on
relative position, with no coordinate or off-diagonal cancellation assumed. -/
theorem arrowCovariance_stationaryModel_translate (D : StationaryModel)
    (i j : Axis) (x y z : Lattice) :
    arrowCovariance D.π i j x y =
      arrowCovariance D.π i j (x + z) (y + z) :=
  (arrowCovariance_translate (D.stationary z) i j x y).symm

/-- Literal transposition covariance at every unconditioned finite torus. -/
theorem arrowCovariance_finiteVolume_transpose (n : ℕ) [NeZero n]
    (i j : Axis) (x y : Lattice) :
    arrowCovariance (finiteVolumeMeasure n) i j x y =
      arrowCovariance (finiteVolumeMeasure n) (axisSwap i) (axisSwap j)
        (swapPoint x) (swapPoint y) :=
  arrowCovariance_transpose
    (CelisoSymmetry.measurePreserving_transpose_finiteVolume n) i j x y

/-- Literal transposition covariance at every zero-winding finite torus. -/
theorem arrowCovariance_zeroWindingFiniteVolume_transpose (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (i j : Axis) (x y : Lattice) :
    arrowCovariance (zeroWindingFiniteVolumeMeasure n) i j x y =
      arrowCovariance (zeroWindingFiniteVolumeMeasure n)
        (axisSwap i) (axisSwap j) (swapPoint x) (swapPoint y) :=
  arrowCovariance_transpose
    (measurePreserving_transpose_zeroWindingFiniteVolume n) i j x y

/-- Literal transposition covariance at every unconditioned torus cluster. -/
theorem arrowCovariance_of_torus_cluster_transpose
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π))
    (i j : Axis) (x y : Lattice) :
    arrowCovariance (π : Measure Environment) i j x y =
      arrowCovariance (π : Measure Environment) (axisSwap i) (axisSwap j)
        (swapPoint x) (swapPoint y) :=
  arrowCovariance_transpose (measurePreserving_transpose_of_torus_cluster hlim) i j x y

/-- Literal transposition covariance at every zero-winding torus cluster. -/
theorem arrowCovariance_of_zeroWinding_cluster_transpose
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (i j : Axis) (x y : Lattice) :
    arrowCovariance (π : Measure Environment) i j x y =
      arrowCovariance (π : Measure Environment) (axisSwap i) (axisSwap j)
        (swapPoint x) (swapPoint y) :=
  arrowCovariance_transpose (measurePreserving_transpose_of_zeroWinding_cluster hlim) i j x y

/-- Arrow covariance on the actual finite balanced torus state space, before
periodic lifting. -/
noncomputable def balancedTorusArrowCovariance (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (z w : Vertex n) (i j : Axis) : ℝ :=
  ∫ ω, (arrowIntValue (ω.1.1.arrow z i) : ℝ) *
    (arrowIntValue (ω.1.1.arrow w j) : ℝ) ∂balancedMeasure n

/-- **Balanced column projection.**  For any fixed horizontal arrow, the sum
of its covariances with every horizontal arrow in the same vertical column is
exactly zero.  This uses the literal balanced boundary condition pointwise. -/
theorem balanced_column_torusArrowCovariance_sum (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (z : Vertex n) :
    (∑ b : ZMod n, balancedTorusArrowCovariance n z (z.1, b) 0 0) = 0 := by
  classical
  unfold balancedTorusArrowCovariance
  rw [← integral_finsetSum]
  · calc
      _ = ∫ _ω, (0 : ℝ) ∂balancedMeasure n := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have hsum : (∑ b : ZMod n,
            (arrowIntValue (ω.1.1.arrow (z.1, b) 0) : ℝ)) = 0 := by
          exact_mod_cast ω.2 z.1
        rw [← Finset.mul_sum, hsum, mul_zero]
      _ = 0 := by simp
  · intro b _hb
    exact Integrable.of_finite

/-- The lifted and unlifted balanced covariance definitions are exactly the
same under the literal periodic lift. -/
theorem arrowCovariance_balancedFiniteVolume_eq_torus (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (i j : Axis) (x y : Lattice) :
    arrowCovariance (balancedFiniteVolumeMeasure n) i j x y =
      balancedTorusArrowCovariance n (vertexMod n x) (vertexMod n y) i j := by
  unfold arrowCovariance balancedTorusArrowCovariance balancedFiniteVolumeMeasure
  have hm : Measurable (fun η : Environment =>
      (arrow i η x : ℝ) * (arrow j η y : ℝ)) :=
    (Int.cast_continuous.measurable.comp (measurable_arrow i x)).mul
      (Int.cast_continuous.measurable.comp (measurable_arrow j y))
  rw [integral_map (measurable_balancedLift n).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [periodicLift_arrow]

/-- Arrow covariance on the actual finite both-zero-winding state space. -/
noncomputable def zeroWindingTorusArrowCovariance (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z w : Vertex n) (i j : Axis) : ℝ :=
  ∫ ω, (arrowIntValue (ω.1.1.arrow z i) : ℝ) *
    (arrowIntValue (ω.1.1.arrow w j) : ℝ) ∂zeroWindingMeasure n

/-- The lifted and unlifted zero-winding covariance definitions likewise agree
under the literal periodic lift. -/
theorem arrowCovariance_zeroWindingFiniteVolume_eq_torus (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (i j : Axis) (x y : Lattice) :
    arrowCovariance (zeroWindingFiniteVolumeMeasure n) i j x y =
      zeroWindingTorusArrowCovariance n (vertexMod n x) (vertexMod n y) i j := by
  unfold arrowCovariance zeroWindingTorusArrowCovariance zeroWindingFiniteVolumeMeasure
  have hm : Measurable (fun η : Environment =>
      (arrow i η x : ℝ) * (arrow j η y : ℝ)) :=
    (Int.cast_continuous.measurable.comp (measurable_arrow i x)).mul
      (Int.cast_continuous.measurable.comp (measurable_arrow j y))
  rw [integral_map (measurable_zeroWindingLift n).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [periodicLift_arrow]

/-- The balanced half of zero winding gives the same exact vertical-column
covariance projection on the actual zero-winding law. -/
theorem zeroWinding_column_torusArrowCovariance_sum (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Vertex n) :
    (∑ b : ZMod n, zeroWindingTorusArrowCovariance n z (z.1, b) 0 0) = 0 := by
  classical
  unfold zeroWindingTorusArrowCovariance
  rw [← integral_finsetSum]
  · calc
      _ = ∫ _ω, (0 : ℝ) ∂zeroWindingMeasure n := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have hsum : (∑ b : ZMod n,
            (arrowIntValue (ω.1.1.arrow (z.1, b) 0) : ℝ)) = 0 := by
          exact_mod_cast ω.2.1 z.1
        rw [← Finset.mul_sum, hsum, mul_zero]
      _ = 0 := by simp
  · intro b _hb
    exact Integrable.of_finite

/-- The additional horizontal zero-winding condition gives a transposed exact
row covariance projection.  No lattice transposition of the one-sided balanced
measure is used. -/
theorem zeroWinding_row_torusArrowCovariance_sum (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Vertex n) :
    (∑ a : ZMod n, zeroWindingTorusArrowCovariance n z (a, z.2) 1 1) = 0 := by
  classical
  unfold zeroWindingTorusArrowCovariance
  rw [← integral_finsetSum]
  · calc
      _ = ∫ _ω, (0 : ℝ) ∂zeroWindingMeasure n := by
        apply integral_congr_ae
        filter_upwards [] with ω
        have hsum : (∑ a : ZMod n,
            (arrowIntValue (ω.1.1.arrow (a, z.2) 1) : ℝ)) = 0 := by
          exact_mod_cast ω.2.2 z.2
        rw [← Finset.mul_sum, hsum, mul_zero]
      _ = 0 := by simp
  · intro a _ha
    exact Integrable.of_finite

end
end SquareIce.TorusLimit
