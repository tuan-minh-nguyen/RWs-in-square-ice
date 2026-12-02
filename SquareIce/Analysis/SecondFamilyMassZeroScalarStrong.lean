import SquareIce.Analysis.B1A2MassZeroCanonical

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Strong mass-zero limit of the scaled scalar correctors

The `eq:mul2` quantities `sqrt μ • u_i` have the literal singular symbols
`sqrt μ * A_i / (μ + Λ)`.  Their mass-zero limit is zero at every frequency:
on `Λ = 0` the transverse numerator vanishes, and off that set ordinary
division applies.  The existing mass-uniform symbol bounds and the scalar
spectral measure of the actual augmented action therefore give strong `L²`
convergence to zero.  Every positive-mass kernel is summable, but no limiting
mass-zero kernel, operator-norm convergence, or general-`Lp` statement is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong
open SquareIce.MassiveHeat SquareIce.Transverse DiscreteMikhlin

noncomputable section

/-- Dominated pointwise convergence of Fourier symbols gives strong
convergence to zero on a vector with the displayed scalar spectral measure.
Only the kernels at the individual indices are required to be summable. -/
theorem tendsto_convolution_zero_of_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (K : ℕ → Lattice → ℂ) (hK : ∀ n, Summable (K n)) (C : ℝ)
    (hbound : ∀ n : ℕ, ∀ x,
      Complex.normSq (coefficientTransform (K n) x) ≤ C)
    (hlim : ∀ x, Tendsto (fun n => coefficientTransform (K n) x) atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (K n) V) atTop (𝓝 0) := by
  let G : ℕ → ℝ := fun n => ∫ x, Complex.normSq (coefficientTransform (K n) x) ∂ν
  have hG : Tendsto G atTop (𝓝 0) := by
    have hD : Tendsto (fun n : ℕ => ∫ x,
        Complex.normSq (coefficientTransform (K n) x) ∂ν)
        atTop (𝓝 (∫ _x : Torus, (0 : ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · exact Eventually.of_forall fun n =>
          (Complex.continuous_normSq.comp
            (coefficientTransform (K n)).continuous).measurable.aestronglyMeasurable
      · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)] using
            hbound n x
      · exact integrable_const C
      · exact ae_of_all _ fun x => by
          have hx := (Complex.continuous_normSq.tendsto (0 : ℂ)).comp (hlim x)
          simpa only [Function.comp_def, Complex.normSq_zero] using hx
    simpa [G] using hD
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hnorm (n : ℕ) : ‖convolutionOperator D 2 (K n) V‖ ^ 2 = G n :=
    norm_convolution_sq_eq_integral_normSq D V ν hν (hK n)
  have hsqrt := hG.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  apply hsqrt.congr
  intro n
  rw [← hnorm n, Real.sqrt_sq (norm_nonneg _)]

/-- At a zero of the mass-zero Dirichlet symbol, both lattice characters
are one. -/
lemma unitExp_eq_one_of_massiveLambda_eq_zero {x y : ℝ}
    (hxy : massiveLambda x y = 0) : unitExp x = 1 ∧ unitExp y = 1 := by
  have hsum : Complex.normSq (unitExp x - 1) + Complex.normSq (unitExp y - 1) = 0 := by
    simpa only [massiveLambda_eq_complexGradientSymbol, complexGradientSymbol] using hxy
  have hx0 : Complex.normSq (unitExp x - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  have hy0 : Complex.normSq (unitExp y - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  exact ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0),
    sub_eq_zero.mp (Complex.normSq_eq_zero.mp hy0)⟩

/-- The first transverse numerator vanishes on the zero Dirichlet fiber. -/
theorem transverseA1_eq_zero_of_massiveLambda_eq_zero (x y : ℝ)
    (hxy : massiveLambda x y = 0) : Transverse.A1 x y = 0 := by
  obtain ⟨hx, hy⟩ := unitExp_eq_one_of_massiveLambda_eq_zero hxy
  simp [Transverse.A1, hx, hy]

/-- The second transverse numerator vanishes on the zero Dirichlet fiber. -/
theorem transverseA2_eq_zero_of_massiveLambda_eq_zero (x y : ℝ)
    (hxy : massiveLambda x y = 0) : Transverse.A2 x y = 0 := by
  obtain ⟨hx, hy⟩ := unitExp_eq_one_of_massiveLambda_eq_zero hxy
  simp [Transverse.A2, hx, hy]

/-- Pointwise mass limit of the literal scaled scalar symbol, first coordinate. -/
theorem tendsto_secondMassiveSymbol1_zero_mass (x y : ℝ) :
    Tendsto (fun μ : ℝ => secondMassiveSymbol1 μ x y) (𝓝 0) (𝓝 0) := by
  by_cases hxy : massiveLambda x y = 0
  · have heq : (fun μ : ℝ => secondMassiveSymbol1 μ x y) = fun _ => 0 := by
      funext μ
      simp [secondMassiveSymbol1, secondSymbolOf,
        transverseA1_eq_zero_of_massiveLambda_eq_zero x y hxy]
    rw [heq]
    exact tendsto_const_nhds
  · have hden : massiveDenominator 0 x y ≠ 0 := by
      simpa [massiveDenominator] using hxy
    have hdenC : ((massiveDenominator 0 x y : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden
    have hreal : Tendsto (fun μ : ℝ => massiveDenominator μ x y) (𝓝 0)
        (𝓝 (massiveDenominator 0 x y)) := by
      unfold massiveDenominator
      simpa using (tendsto_id.add_const (massiveLambda x y) :
        Tendsto (fun μ : ℝ => μ + massiveLambda x y) (𝓝 0)
          (𝓝 (0 + massiveLambda x y)))
    have hcomplex : Tendsto (fun μ : ℝ => (massiveDenominator μ x y : ℂ)) (𝓝 0)
        (𝓝 ((massiveDenominator 0 x y : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hsqrtReal : Tendsto (fun μ : ℝ => Real.sqrt μ) (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    have hsqrt : Tendsto (fun μ : ℝ => (Real.sqrt μ : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrtReal
    have hnum := hsqrt.mul_const (Transverse.A1 x y)
    have hdiv := hnum.div hcomplex hdenC
    change Tendsto (fun μ : ℝ =>
      (Real.sqrt μ : ℂ) * Transverse.A1 x y / (massiveDenominator μ x y : ℂ))
      (𝓝 0) (𝓝 ((0 : ℂ) * Transverse.A1 x y / (massiveDenominator 0 x y : ℂ))) at hdiv
    simpa only [secondMassiveSymbol1, secondSymbolOf, zero_mul, zero_div] using hdiv

/-- Pointwise mass limit of the literal scaled scalar symbol, second coordinate. -/
theorem tendsto_secondMassiveSymbol2_zero_mass (x y : ℝ) :
    Tendsto (fun μ : ℝ => secondMassiveSymbol2 μ x y) (𝓝 0) (𝓝 0) := by
  by_cases hxy : massiveLambda x y = 0
  · have heq : (fun μ : ℝ => secondMassiveSymbol2 μ x y) = fun _ => 0 := by
      funext μ
      simp [secondMassiveSymbol2, secondSymbolOf,
        transverseA2_eq_zero_of_massiveLambda_eq_zero x y hxy]
    rw [heq]
    exact tendsto_const_nhds
  · have hden : massiveDenominator 0 x y ≠ 0 := by
      simpa [massiveDenominator] using hxy
    have hdenC : ((massiveDenominator 0 x y : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden
    have hreal : Tendsto (fun μ : ℝ => massiveDenominator μ x y) (𝓝 0)
        (𝓝 (massiveDenominator 0 x y)) := by
      unfold massiveDenominator
      simpa using (tendsto_id.add_const (massiveLambda x y) :
        Tendsto (fun μ : ℝ => μ + massiveLambda x y) (𝓝 0)
          (𝓝 (0 + massiveLambda x y)))
    have hcomplex : Tendsto (fun μ : ℝ => (massiveDenominator μ x y : ℂ)) (𝓝 0)
        (𝓝 ((massiveDenominator 0 x y : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hsqrtReal : Tendsto (fun μ : ℝ => Real.sqrt μ) (𝓝 0) (𝓝 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    have hsqrt : Tendsto (fun μ : ℝ => (Real.sqrt μ : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrtReal
    have hnum := hsqrt.mul_const (Transverse.A2 x y)
    have hdiv := hnum.div hcomplex hdenC
    change Tendsto (fun μ : ℝ =>
      (Real.sqrt μ : ℂ) * Transverse.A2 x y / (massiveDenominator μ x y : ℂ))
      (𝓝 0) (𝓝 ((0 : ℂ) * Transverse.A2 x y / (massiveDenominator 0 x y : ℂ))) at hdiv
    simpa only [secondMassiveSymbol2, secondSymbolOf, zero_mul, zero_div] using hdiv

/-- The first scaled scalar symbol evaluated on a torus frequency. -/
def secondScalarSymbol1Torus (μ : ℝ) (z : TwoTorus) : ℂ :=
  periodicSecondSymbol1 μ (representative z 0) (representative z 1)

/-- The second scaled scalar symbol evaluated on a torus frequency. -/
def secondScalarSymbol2Torus (μ : ℝ) (z : TwoTorus) : ℂ :=
  periodicSecondSymbol2 μ (representative z 0) (representative z 1)

/-- The first positive-mass scalar symbol as a continuous torus function. -/
def secondScalarContinuousSymbol1 (μ : ℝ) (hμ : 0 < μ) : C(TwoTorus, ℂ) :=
  periodicContinuousMap2 (periodicSecondSymbol1 μ)
    (contDiff_periodicSecondSymbol1 hμ).continuous
    (periodic_x_periodicSecondSymbol1 μ)
    (periodic_y_periodicSecondSymbol1 μ)

/-- The second positive-mass scalar symbol as a continuous torus function. -/
def secondScalarContinuousSymbol2 (μ : ℝ) (hμ : 0 < μ) : C(TwoTorus, ℂ) :=
  periodicContinuousMap2 (periodicSecondSymbol2 μ)
    (contDiff_periodicSecondSymbol2 hμ).continuous
    (periodic_x_periodicSecondSymbol2 μ)
    (periodic_y_periodicSecondSymbol2 μ)

@[simp] lemma secondScalarContinuousSymbol1_apply (μ : ℝ) (hμ : 0 < μ)
    (z : TwoTorus) : secondScalarContinuousSymbol1 μ hμ z = secondScalarSymbol1Torus μ z :=
  periodicContinuousMap2_representative _ _ _ _ z

@[simp] lemma secondScalarContinuousSymbol2_apply (μ : ℝ) (hμ : 0 < μ)
    (z : TwoTorus) : secondScalarContinuousSymbol2 μ hμ z = secondScalarSymbol2Torus μ z :=
  periodicContinuousMap2_representative _ _ _ _ z

lemma mFourierCoeff_secondScalarContinuousSymbol1 (μ : ℝ) (hμ : 0 < μ)
    (k : TwoIndex) :
    UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol1 μ hμ) k =
      periodicSecondSymbol1Kernel μ k := by
  unfold periodicSecondSymbol1Kernel
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [secondScalarContinuousSymbol1_apply, secondScalarSymbol1Torus]

lemma mFourierCoeff_secondScalarContinuousSymbol2 (μ : ℝ) (hμ : 0 < μ)
    (k : TwoIndex) :
    UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol2 μ hμ) k =
      periodicSecondSymbol2Kernel μ k := by
  unfold periodicSecondSymbol2Kernel
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [secondScalarContinuousSymbol2_apply, secondScalarSymbol2Torus]

/-- Fourier reconstruction of the first scaled scalar symbol on the square
lattice. -/
theorem coefficientTransform_periodicSecondScalar1Lattice (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (fun z : Lattice =>
      periodicSecondSymbol1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        secondScalarSymbol1Torus μ x := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol1 μ hμ)) := by
    have heq : (fun k : TwoIndex =>
        UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol1 μ hμ) k) =
        periodicSecondSymbol1Kernel μ := by
      funext k
      exact mFourierCoeff_secondScalarContinuousSymbol1 μ hμ k
    change Summable (fun k : TwoIndex =>
      UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol1 μ hμ) k)
    rw [heq]
    exact summable_periodicSecondSymbol1Kernel hμ
  calc
    coefficientTransform (fun z : Lattice =>
        periodicSecondSymbol1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        ∑' z : Lattice, periodicSecondSymbol1Kernel μ ((finTwoArrowEquiv ℤ).symm z) *
          character z x := coefficientTransform_apply
      ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
        (summable_periodicSecondSymbol1Kernel hμ)) x
    _ = ∑' n : TwoIndex, periodicSecondSymbol1Kernel μ n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        periodicSecondSymbol1Kernel μ n * UnitAddTorus.mFourier n x)
    _ = ∑' n : TwoIndex,
        UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol1 μ hμ) n •
          UnitAddTorus.mFourier n x := by
      apply tsum_congr
      intro n
      rw [mFourierCoeff_secondScalarContinuousSymbol1]
      rfl
    _ = secondScalarContinuousSymbol1 μ hμ x :=
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
    _ = secondScalarSymbol1Torus μ x := secondScalarContinuousSymbol1_apply μ hμ x

/-- Fourier reconstruction of the second scaled scalar symbol on the square
lattice. -/
theorem coefficientTransform_periodicSecondScalar2Lattice (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (fun z : Lattice =>
      periodicSecondSymbol2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        secondScalarSymbol2Torus μ x := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol2 μ hμ)) := by
    have heq : (fun k : TwoIndex =>
        UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol2 μ hμ) k) =
        periodicSecondSymbol2Kernel μ := by
      funext k
      exact mFourierCoeff_secondScalarContinuousSymbol2 μ hμ k
    change Summable (fun k : TwoIndex =>
      UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol2 μ hμ) k)
    rw [heq]
    exact summable_periodicSecondSymbol2Kernel hμ
  calc
    coefficientTransform (fun z : Lattice =>
        periodicSecondSymbol2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        ∑' z : Lattice, periodicSecondSymbol2Kernel μ ((finTwoArrowEquiv ℤ).symm z) *
          character z x := coefficientTransform_apply
      ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr
        (summable_periodicSecondSymbol2Kernel hμ)) x
    _ = ∑' n : TwoIndex, periodicSecondSymbol2Kernel μ n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        periodicSecondSymbol2Kernel μ n * UnitAddTorus.mFourier n x)
    _ = ∑' n : TwoIndex,
        UnitAddTorus.mFourierCoeff (secondScalarContinuousSymbol2 μ hμ) n •
          UnitAddTorus.mFourier n x := by
      apply tsum_congr
      intro n
      rw [mFourierCoeff_secondScalarContinuousSymbol2]
      rfl
    _ = secondScalarContinuousSymbol2 μ hμ x :=
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
    _ = secondScalarSymbol2Torus μ x := secondScalarContinuousSymbol2_apply μ hμ x

lemma coefficientTransform_smoothSecondScalar1 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ)) x =
      secondScalarSymbol1Torus μ x := by
  have heq : smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ) =
      (fun z : Lattice => periodicSecondSymbol1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) := by
    funext z
    exact (periodicSecondSymbol1Kernel_eq_periodicKernel2 hμ _).symm
  rw [heq]
  exact coefficientTransform_periodicSecondScalar1Lattice μ hμ x

lemma coefficientTransform_smoothSecondScalar2 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ)) x =
      secondScalarSymbol2Torus μ x := by
  have heq : smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ) =
      (fun z : Lattice => periodicSecondSymbol2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) := by
    funext z
    exact (periodicSecondSymbol2Kernel_eq_periodicKernel2 hμ _).symm
  rw [heq]
  exact coefficientTransform_periodicSecondScalar2Lattice μ hμ x

/-- Exact Fourier symbol of the reflected first actual scalar kernel. -/
theorem coefficientTransform_actualSecondKernelOne (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (actualSecondKernelOne μ) x = secondScalarSymbol1Torus μ (-x) := by
  unfold actualSecondKernelOne
  rw [coefficientTransform_reflect
    (summable_smoothPeriodicKernel2Lattice (contDiff_periodicSecondSymbol1 hμ)
      (periodic_x_periodicSecondSymbol1 μ) (periodic_y_periodicSecondSymbol1 μ)),
    coefficientTransform_smoothSecondScalar1 μ hμ]

/-- Exact Fourier symbol of the reflected second actual scalar kernel. -/
theorem coefficientTransform_actualSecondKernelTwo (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (actualSecondKernelTwo μ) x = secondScalarSymbol2Torus μ (-x) := by
  unfold actualSecondKernelTwo
  rw [coefficientTransform_reflect
    (summable_smoothPeriodicKernel2Lattice (contDiff_periodicSecondSymbol2 hμ)
      (periodic_x_periodicSecondSymbol2 μ) (periodic_y_periodicSecondSymbol2 μ)),
    coefficientTransform_smoothSecondScalar2 μ hμ]

lemma normSq_coefficientTransform_actualSecondKernelOne_le {μ : ℝ} (hμ : 0 < μ)
    (x : Torus) :
    Complex.normSq (coefficientTransform (actualSecondKernelOne μ) x) ≤ 1 := by
  rw [coefficientTransform_actualSecondKernelOne μ hμ, Complex.normSq_eq_norm_sq]
  have h : ‖secondScalarSymbol1Torus μ (-x)‖ ≤ 1 :=
    norm_periodicSecondSymbol1_le hμ _ _
  nlinarith [norm_nonneg (secondScalarSymbol1Torus μ (-x))]

lemma normSq_coefficientTransform_actualSecondKernelTwo_le {μ : ℝ} (hμ : 0 < μ)
    (x : Torus) :
    Complex.normSq (coefficientTransform (actualSecondKernelTwo μ) x) ≤ 1 := by
  rw [coefficientTransform_actualSecondKernelTwo μ hμ, Complex.normSq_eq_norm_sq]
  have h : ‖secondScalarSymbol2Torus μ (-x)‖ ≤ 1 :=
    norm_periodicSecondSymbol2_le hμ _ _
  nlinarith [norm_nonneg (secondScalarSymbol2Torus μ (-x))]

/-- Sequence form of the first scalar symbol's pointwise mass limit. -/
theorem tendsto_secondScalarSymbol1Torus_zero_mass_seq
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (z : TwoTorus) :
    Tendsto (fun n => secondScalarSymbol1Torus (μ n) z) atTop (𝓝 0) := by
  simpa only [secondScalarSymbol1Torus, periodicSecondSymbol1, Function.comp_def] using
    (tendsto_secondMassiveSymbol1_zero_mass
      (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)).comp hμ

/-- Sequence form of the second scalar symbol's pointwise mass limit. -/
theorem tendsto_secondScalarSymbol2Torus_zero_mass_seq
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (z : TwoTorus) :
    Tendsto (fun n => secondScalarSymbol2Torus (μ n) z) atTop (𝓝 0) := by
  simpa only [secondScalarSymbol2Torus, periodicSecondSymbol2, Function.comp_def] using
    (tendsto_secondMassiveSymbol2_zero_mass
      (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)).comp hμ

/-- The literal first raw scaled-scalar convolution tends strongly to zero on
any vector carrying the displayed scalar spectral measure. -/
theorem tendsto_actualSecondKernelOne_zero_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (actualSecondKernelOne (μ n)) V)
      atTop (𝓝 0) := by
  apply tendsto_convolution_zero_of_spectral D V ν hν _
    (fun n => summable_actualSecondKernelOne (hμpos n)) 1
  · intro n x
    exact normSq_coefficientTransform_actualSecondKernelOne_le (hμpos n) x
  · intro x
    apply (tendsto_secondScalarSymbol1Torus_zero_mass_seq μ hμ (-x)).congr
    intro n
    exact (coefficientTransform_actualSecondKernelOne (μ n) (hμpos n) x).symm

/-- The literal second raw scaled-scalar convolution tends strongly to zero. -/
theorem tendsto_actualSecondKernelTwo_zero_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (actualSecondKernelTwo (μ n)) V)
      atTop (𝓝 0) := by
  apply tendsto_convolution_zero_of_spectral D V ν hν _
    (fun n => summable_actualSecondKernelTwo (hμpos n)) 1
  · intro n x
    exact normSq_coefficientTransform_actualSecondKernelTwo_le (hμpos n) x
  · intro x
    apply (tendsto_secondScalarSymbol2Torus_zero_mass_seq μ hμ (-x)).congr
    intro n
    exact (coefficientTransform_actualSecondKernelTwo (μ n) (hμpos n) x).symm

/-- Strong physical `L²` mass-zero limit of `sqrt μ` times the first actual
scalar corrector, for every observable on the augmented model. -/
theorem tendsto_sqrt_smul_streamCorrectorOne_zero (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) • streamCorrectorOne D 2 (μ n) V)
      atTop (𝓝 0) := by
  apply (tendsto_actualSecondKernelOne_zero_spectral D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ).congr'
  exact Eventually.of_forall fun n => (sqrt_smul_streamCorrectorOne_apply D 2 (hμpos n) V).symm

/-- Strong physical `L²` mass-zero limit of `sqrt μ` times the second actual
scalar corrector, for every observable on the augmented model. -/
theorem tendsto_sqrt_smul_streamCorrectorTwo_zero (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) • streamCorrectorTwo D 2 (μ n) V)
      atTop (𝓝 0) := by
  apply (tendsto_actualSecondKernelTwo_zero_spectral D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ).congr'
  exact Eventually.of_forall fun n => (sqrt_smul_streamCorrectorTwo_apply D 2 (hμpos n) V).symm

end

end SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong
