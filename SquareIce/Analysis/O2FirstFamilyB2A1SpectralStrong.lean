import SquareIce.Analysis.B2A2MassZeroSpectralStrong
import SquareIce.Analysis.B2A1FullRangeLp
import SquareIce.Analysis.StreamGradientPhaseCorrectorL2

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Strong mass-zero approximation for the raw B2A1 matrix rows

The southwest and north rows of the first stream-corrector matrix use the
literal `b₂A₁` symbol.  At zero resolvent denominator its numerator also
vanishes, so
the pointwise mass limit exists at every frequency.  The general spectral
Cauchy theorem on the actual nonperiodic augmented action then gives strong
physical `L²` limits.  The mass-zero kernel is not asserted to be summable,
and no operator-norm approximation is claimed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroB2A1Strong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2
open SquareIce.MassiveHeat SquareIce.Transverse DiscreteMikhlin

noncomputable section

/-- The B2A1 numerator vanishes at every zero of the mass-zero resolvent
 denominator, hence Lean's quotient has the correct zero-mode value. -/
theorem firstFamilyB2A1_eq_zero_of_massiveLambda_eq_zero
    (μ x y : ℝ) (hxy : massiveLambda x y = 0) :
    firstFamilyB2A1 μ x y = 0 := by
  have hsum : Complex.normSq (unitExp x - 1) + Complex.normSq (unitExp y - 1) = 0 := by
    simpa only [massiveLambda_eq_complexGradientSymbol, complexGradientSymbol] using hxy
  have hx0 : Complex.normSq (unitExp x - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  have hy0 : Complex.normSq (unitExp y - 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (unitExp x - 1),
      Complex.normSq_nonneg (unitExp y - 1)]
  have hx : unitExp x = 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0)
  have hy : unitExp y = 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hy0)
  simp [firstFamilyB2A1, Transverse.A1, hx, hy]

/-- Pointwise convergence of the singular B2A1 symbol as the mass tends to
zero.  Away from the zero set this is ordinary division; on that set the
function is identically zero in the mass parameter. -/
theorem tendsto_firstFamilyB2A1_zero_mass (x y : ℝ) :
    Tendsto (fun μ : ℝ => firstFamilyB2A1 μ x y) (𝓝 0)
      (𝓝 (firstFamilyB2A1 0 x y)) := by
  by_cases hxy : massiveLambda x y = 0
  · have heq : (fun μ : ℝ => firstFamilyB2A1 μ x y) = fun _ => 0 := by
      funext μ
      exact firstFamilyB2A1_eq_zero_of_massiveLambda_eq_zero μ x y hxy
    rw [heq, firstFamilyB2A1_eq_zero_of_massiveLambda_eq_zero 0 x y hxy]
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
    exact tendsto_const_nhds.div hcomplex hdenC

/-- The literal `b₂A₁` symbol in period-one coordinates on the standard torus. -/
def b2A1SymbolTorus (μ : ℝ) : TwoTorus → ℂ :=
  secondOrderTorusLift (periodicB2A1 μ)

/-- The mass-uniform bound two retains the exact coordinate-swapped channel. -/
theorem norm_b2A1SymbolTorus_le {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖b2A1SymbolTorus μ z‖ ≤ 2 := by
  simpa only [b2A1SymbolTorus, secondOrderTorusLift, periodicB2A1,
    firstFamilyB2A1C0, firstFamilyB1A2C0] using
    norm_firstFamilyB2A1_le_two hμ
      (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)

/-- Every fixed torus frequency has the literal mass-zero B2A1 symbol as its
one-sided (indeed two-sided) mass limit. -/
theorem tendsto_b2A1SymbolTorus_zero_mass (z : TwoTorus) :
    Tendsto (fun μ : ℝ => b2A1SymbolTorus μ z) (𝓝 0)
      (𝓝 (b2A1SymbolTorus 0 z)) := by
  exact tendsto_firstFamilyB2A1_zero_mass
    (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)

/-- Sequence form of pointwise mass approximation. -/
theorem tendsto_b2A1SymbolTorus_zero_mass_seq
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (z : TwoTorus) :
    Tendsto (fun n => b2A1SymbolTorus (μ n) z) atTop
      (𝓝 (b2A1SymbolTorus 0 z)) :=
  (tendsto_b2A1SymbolTorus_zero_mass z).comp hμ

/-- The literal positive-mass B2A1 symbol as a continuous torus function. -/
def b2A1ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) : C(TwoTorus, ℂ) :=
  periodicContinuousMap2 (periodicB2A1 μ)
    (contDiff_periodicB2A1 hμ).continuous
    (periodic_x_periodicB2A1 μ)
    (periodic_y_periodicB2A1 μ)

@[simp] lemma b2A1ContinuousSymbol_apply (μ : ℝ) (hμ : 0 < μ) (z : TwoTorus) :
    b2A1ContinuousSymbol μ hμ z = b2A1SymbolTorus μ z :=
  periodicContinuousMap2_representative _ _ _ _ z

lemma mFourierCoeff_b2A1ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) (k : TwoIndex) :
    UnitAddTorus.mFourierCoeff (b2A1ContinuousSymbol μ hμ) k =
      periodicB2A1Kernel μ k := by
  unfold periodicB2A1Kernel
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [b2A1ContinuousSymbol_apply,
    b2A1SymbolTorus, secondOrderTorusLift]

/-- Fourier reconstruction of the raw positive-mass B2A1 symbol, reindexed
from `TwoIndex` to the physical square lattice. -/
theorem coefficientTransform_periodicB2A1Lattice (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (fun z : Lattice =>
      periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x = b2A1SymbolTorus μ x := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (b2A1ContinuousSymbol μ hμ)) := by
    have heq : (fun k : TwoIndex =>
        UnitAddTorus.mFourierCoeff (b2A1ContinuousSymbol μ hμ) k) =
        periodicB2A1Kernel μ := by
      funext k
      exact mFourierCoeff_b2A1ContinuousSymbol μ hμ k
    change Summable (fun k : TwoIndex =>
      UnitAddTorus.mFourierCoeff (b2A1ContinuousSymbol μ hμ) k)
    rw [heq]
    exact summable_periodicB2A1Kernel hμ
  calc
    coefficientTransform (fun z : Lattice =>
        periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        ∑' z : Lattice, periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z) *
          character z x := coefficientTransform_apply
      ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_periodicB2A1Kernel hμ)) x
    _ = ∑' n : TwoIndex, periodicB2A1Kernel μ n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        periodicB2A1Kernel μ n * UnitAddTorus.mFourier n x)
    _ = ∑' n : TwoIndex,
        UnitAddTorus.mFourierCoeff (b2A1ContinuousSymbol μ hμ) n •
          UnitAddTorus.mFourier n x := by
      apply tsum_congr
      intro n
      rw [mFourierCoeff_b2A1ContinuousSymbol]
      rfl
    _ = b2A1ContinuousSymbol μ hμ x :=
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
    _ = b2A1SymbolTorus μ x := b2A1ContinuousSymbol_apply μ hμ x

lemma coefficientTransform_smoothB2A1 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (smoothPeriodicKernel2Lattice (periodicB2A1 μ)) x =
      b2A1SymbolTorus μ x := by
  have heq : smoothPeriodicKernel2Lattice (periodicB2A1 μ) =
      (fun z : Lattice => periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z)) := by
    funext z
    exact (periodicB2A1Kernel_eq_periodicKernel2 hμ _).symm
  rw [heq]
  exact coefficientTransform_periodicB2A1Lattice μ hμ x

lemma coefficientTransform_reflectedB2A1 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (reflectedB2A1 μ) x = b2A1SymbolTorus μ (-x) := by
  rw [coefficientTransform_reflect
    (summable_smoothPeriodicKernel2Lattice (contDiff_periodicB2A1 hμ)
      (periodic_x_periodicB2A1 μ) (periodic_y_periodicB2A1 μ)),
    coefficientTransform_smoothB2A1 μ hμ]

/-- Exact Fourier symbol of the literal southwest B2A1 row of `D u₁`. -/
theorem coefficientTransform_streamGradientOne_one (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelOne μ 1) x =
      -(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x *
        b2A1SymbolTorus μ (-x) := by
  change coefficientTransform (fun z => -(SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0 + step 1) (reflectedB2A1 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB2A1 hμ) _),
    coefficientTransform_translate (summable_reflectedB2A1 hμ),
    coefficientTransform_reflectedB2A1 μ hμ]
  ring

/-- Exact Fourier symbol of the literal north B2A1 row of `D u₁`. -/
theorem coefficientTransform_streamGradientOne_three (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelOne μ 3) x =
      (SquareIce.Stream.faceScale : ℂ) * character (step 1) x *
        b2A1SymbolTorus μ (-x) := by
  change coefficientTransform (fun z => (SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 1) (reflectedB2A1 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB2A1 hμ) _),
    coefficientTransform_translate (summable_reflectedB2A1 hμ),
    coefficientTransform_reflectedB2A1 μ hμ]
  ring

lemma normSq_scaled_b2A1_sub_le (a : ℂ) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (x : Torus) :
    Complex.normSq (a * (b2A1SymbolTorus μ x - b2A1SymbolTorus ν x)) ≤
      16 * ‖a‖ ^ 2 := by
  have hsub : ‖b2A1SymbolTorus μ x - b2A1SymbolTorus ν x‖ ≤ 4 := by
    calc
      ‖b2A1SymbolTorus μ x - b2A1SymbolTorus ν x‖ ≤
          ‖b2A1SymbolTorus μ x‖ + ‖b2A1SymbolTorus ν x‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add (norm_b2A1SymbolTorus_le hμ _)
        (norm_b2A1SymbolTorus_le hν _)
      _ = 4 := by norm_num
  calc
    Complex.normSq (a * (b2A1SymbolTorus μ x - b2A1SymbolTorus ν x)) =
        (‖a‖ * ‖b2A1SymbolTorus μ x - b2A1SymbolTorus ν x‖) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul]
    _ ≤ (‖a‖ * 4) ^ 2 := by gcongr
    _ = 16 * ‖a‖ ^ 2 := by ring

lemma tendsto_scaled_b2A1_sub_zero (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0))
    (a : ℂ) (x : Torus) :
    Tendsto (fun p : ℕ × ℕ =>
      a * (b2A1SymbolTorus (μ p.1) (-x) - b2A1SymbolTorus (μ p.2) (-x)))
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(b, 0), fun _p hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(0, b), fun _p hp => hp.2⟩
  have hl : Tendsto (fun p : ℕ × ℕ => b2A1SymbolTorus (μ p.1) (-x)) atTop
      (𝓝 (b2A1SymbolTorus 0 (-x))) :=
    (tendsto_b2A1SymbolTorus_zero_mass_seq μ hμ (-x)).comp hfst
  have hr : Tendsto (fun p : ℕ × ℕ => b2A1SymbolTorus (μ p.2) (-x)) atTop
      (𝓝 (b2A1SymbolTorus 0 (-x))) :=
    (tendsto_b2A1SymbolTorus_zero_mass_seq μ hμ (-x)).comp hsnd
  have hsub : Tendsto (fun p : ℕ × ℕ =>
      b2A1SymbolTorus (μ p.1) (-x) - b2A1SymbolTorus (μ p.2) (-x))
      atTop (𝓝 (0 : ℂ)) := by
    convert hl.sub hr using 1
    simp
  simpa using tendsto_const_nhds.mul hsub

lemma coefficientTransform_streamGradientOne_one_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelOne μ 1 z -
      streamGradientKernelOne ν 1 z) x =
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
        (b2A1SymbolTorus μ (-x) - b2A1SymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelOne hμ 1)
    (summable_streamGradientKernelOne hν 1),
    coefficientTransform_streamGradientOne_one μ hμ,
    coefficientTransform_streamGradientOne_one ν hν]
  ring

lemma coefficientTransform_streamGradientOne_three_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelOne μ 3 z -
      streamGradientKernelOne ν 3 z) x =
      ((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) *
        (b2A1SymbolTorus μ (-x) - b2A1SymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelOne hμ 3)
    (summable_streamGradientKernelOne hν 3),
    coefficientTransform_streamGradientOne_three μ hμ,
    coefficientTransform_streamGradientOne_three ν hν]
  ring

/-- Strong mass-zero Cauchy property of the actual southwest B2A1 row on any vector
carrying the displayed scalar spectral measure. -/
theorem cauchySeq_streamGradientOne_one_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelOne (hμpos n) 1)
    (16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientOne_one_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq ((-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
          (b2A1SymbolTorus (μ p.1) (-x) - b2A1SymbolTorus (μ p.2) (-x))) ≤
          16 * ‖-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x‖ ^ 2 :=
        normSq_scaled_b2A1_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_neg, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b2A1_sub_zero μ hμ
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientOne_one_sub (hμpos p.1) (hμpos p.2) x).symm

/-- The corresponding strong Cauchy property for the north B2A1 row. -/
theorem cauchySeq_streamGradientOne_three_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelOne (hμpos n) 3)
    (16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientOne_three_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq (((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) *
          (b2A1SymbolTorus (μ p.1) (-x) - b2A1SymbolTorus (μ p.2) (-x))) ≤
          16 * ‖(SquareIce.Stream.faceScale : ℂ) * character (step 1) x‖ ^ 2 :=
        normSq_scaled_b2A1_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b2A1_sub_zero μ hμ
      ((SquareIce.Stream.faceScale : ℂ) * character (step 1) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientOne_three_sub (hμpos p.1) (hμpos p.2) x).symm

/-- Existence of a strong physical `L²` mass-zero limit for the southwest row. -/
theorem exists_strong_massZero_southwest_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientOne_one_spectral D V ν hν μ hμpos hμ)

/-- Existence of the corresponding strong limit for the north row. -/
theorem exists_strong_massZero_north_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientOne_three_spectral D V ν hν μ hμpos hμ)

/-- Chosen strong mass-zero limit of the southwest row on a fixed spectral vector
and mass sequence. -/
noncomputable def massZeroSouthwestStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_southwest_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroSouthwestStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V)
      atTop (𝓝 (massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_southwest_spectral D V ν hν μ hμpos hμ)

/-- The southwest limit retains the exact physical B2A1 row bound. -/
theorem norm_massZeroSouthwestStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelOne (μ n) 1)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientOne_one_L2 D (hμpos n)) V

/-- Chosen strong mass-zero limit of the north row. -/
noncomputable def massZeroNorthStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_north_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroNorthStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V)
      atTop (𝓝 (massZeroNorthStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_north_spectral D V ν hν μ hμpos hμ)

/-- The north limit retains the same physical row bound. -/
theorem norm_massZeroNorthStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroNorthStrongLimit D V ν hν μ hμpos hμ‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroNorthStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelOne (μ n) 3)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientOne_three_L2 D (hμpos n)) V

end

end SquareIce.MassiveMultiplier.MassZeroB2A1Strong
