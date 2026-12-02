import SquareIce.Analysis.B2A2MassZeroSpectralStrong
import SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysical

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Strong mass-zero approximation for the raw B1A2 matrix rows

The two remaining rows of the second stream-corrector matrix use the literal
`b₁A₂` symbol.  At zero resolvent denominator its numerator also vanishes, so
the pointwise mass limit exists at every frequency.  The general spectral
Cauchy theorem on the actual nonperiodic augmented action then gives strong
physical `L²` limits.  The mass-zero kernel is not asserted to be summable,
and no operator-norm approximation is claimed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroB1A2Strong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.MassiveHeat SquareIce.Transverse DiscreteMikhlin
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin

noncomputable section

/-- The B1A2 numerator vanishes at every zero of the mass-zero resolvent
 denominator, hence Lean's quotient has the correct zero-mode value. -/
theorem firstFamilyB1A2_eq_zero_of_massiveLambda_eq_zero
    (μ x y : ℝ) (hxy : massiveLambda x y = 0) :
    firstFamilyB1A2 μ x y = 0 := by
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
  simp [firstFamilyB1A2, Transverse.A2, hx, hy]

/-- Pointwise convergence of the singular B1A2 symbol as the mass tends to
zero.  Away from the zero set this is ordinary division; on that set the
function is identically zero in the mass parameter. -/
theorem tendsto_firstFamilyB1A2_zero_mass (x y : ℝ) :
    Tendsto (fun μ : ℝ => firstFamilyB1A2 μ x y) (𝓝 0)
      (𝓝 (firstFamilyB1A2 0 x y)) := by
  by_cases hxy : massiveLambda x y = 0
  · have heq : (fun μ : ℝ => firstFamilyB1A2 μ x y) = fun _ => 0 := by
      funext μ
      exact firstFamilyB1A2_eq_zero_of_massiveLambda_eq_zero μ x y hxy
    rw [heq, firstFamilyB1A2_eq_zero_of_massiveLambda_eq_zero 0 x y hxy]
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

/-- Every fixed torus frequency has the literal mass-zero B1A2 symbol as its
one-sided (indeed two-sided) mass limit. -/
theorem tendsto_massiveSymbolTorus_zero_mass (z : TwoTorus) :
    Tendsto (fun μ : ℝ => massiveSymbolTorus μ z) (𝓝 0)
      (𝓝 (massiveSymbolTorus 0 z)) := by
  exact tendsto_firstFamilyB1A2_zero_mass
    (2 * Real.pi * representative z 0) (2 * Real.pi * representative z 1)

/-- Sequence form of pointwise mass approximation. -/
theorem tendsto_massiveSymbolTorus_zero_mass_seq
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (z : TwoTorus) :
    Tendsto (fun n => massiveSymbolTorus (μ n) z) atTop
      (𝓝 (massiveSymbolTorus 0 z)) :=
  (tendsto_massiveSymbolTorus_zero_mass z).comp hμ

/-- The literal positive-mass B1A2 symbol as a continuous torus function. -/
def b1A2ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) : C(TwoTorus, ℂ) :=
  periodicContinuousMap2 (periodicB1A2 μ)
    (contDiff_periodicB1A2 hμ).continuous
    (periodic_x_periodicB1A2 μ)
    (periodic_y_periodicB1A2 μ)

@[simp] lemma b1A2ContinuousSymbol_apply (μ : ℝ) (hμ : 0 < μ) (z : TwoTorus) :
    b1A2ContinuousSymbol μ hμ z = massiveSymbolTorus μ z :=
  periodicContinuousMap2_representative _ _ _ _ z

lemma mFourierCoeff_b1A2ContinuousSymbol (μ : ℝ) (hμ : 0 < μ) (k : TwoIndex) :
    UnitAddTorus.mFourierCoeff (b1A2ContinuousSymbol μ hμ) k =
      massiveB1A2Kernel μ k := by
  unfold massiveB1A2Kernel
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [b1A2ContinuousSymbol_apply]

/-- Fourier reconstruction of the raw positive-mass B1A2 symbol, reindexed
from `TwoIndex` to the physical square lattice. -/
theorem coefficientTransform_periodicB1A2Lattice (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (fun z : Lattice =>
      massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x = massiveSymbolTorus μ x := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (b1A2ContinuousSymbol μ hμ)) := by
    have heq : (fun k : TwoIndex =>
        UnitAddTorus.mFourierCoeff (b1A2ContinuousSymbol μ hμ) k) =
        massiveB1A2Kernel μ := by
      funext k
      exact mFourierCoeff_b1A2ContinuousSymbol μ hμ k
    change Summable (fun k : TwoIndex =>
      UnitAddTorus.mFourierCoeff (b1A2ContinuousSymbol μ hμ) k)
    rw [heq]
    exact summable_massiveB1A2Kernel hμ
  calc
    coefficientTransform (fun z : Lattice =>
        massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) x =
        ∑' z : Lattice, massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z) *
          character z x := coefficientTransform_apply
      ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_massiveB1A2Kernel hμ)) x
    _ = ∑' n : TwoIndex, massiveB1A2Kernel μ n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        massiveB1A2Kernel μ n * UnitAddTorus.mFourier n x)
    _ = ∑' n : TwoIndex,
        UnitAddTorus.mFourierCoeff (b1A2ContinuousSymbol μ hμ) n •
          UnitAddTorus.mFourier n x := by
      apply tsum_congr
      intro n
      rw [mFourierCoeff_b1A2ContinuousSymbol]
      rfl
    _ = b1A2ContinuousSymbol μ hμ x :=
      (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
    _ = massiveSymbolTorus μ x := b1A2ContinuousSymbol_apply μ hμ x

lemma coefficientTransform_smoothB1A2 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (smoothPeriodicKernel2Lattice (periodicB1A2 μ)) x =
      massiveSymbolTorus μ x := by
  have heq : smoothPeriodicKernel2Lattice (periodicB1A2 μ) =
      (fun z : Lattice => massiveB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z)) := by
    funext z
    exact (massiveB1A2Kernel_eq_periodicKernel2 hμ _).symm
  rw [heq]
  exact coefficientTransform_periodicB1A2Lattice μ hμ x

lemma coefficientTransform_reflectedB1A2 (μ : ℝ) (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (reflectedB1A2 μ) x = massiveSymbolTorus μ (-x) := by
  rw [coefficientTransform_reflect
    (summable_smoothPeriodicKernel2Lattice (contDiff_periodicB1A2 hμ)
      (periodic_x_periodicB1A2 μ) (periodic_y_periodicB1A2 μ)),
    coefficientTransform_smoothB1A2 μ hμ]

/-- Exact Fourier symbol of the literal east B1A2 row of `D u₂`. -/
theorem coefficientTransform_streamGradientTwo_zero (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelTwo μ 0) x =
      -(SquareIce.Stream.faceScale : ℂ) * character (step 0) x *
        massiveSymbolTorus μ (-x) := by
  change coefficientTransform (fun z => -(SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0) (reflectedB1A2 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB1A2 hμ) _),
    coefficientTransform_translate (summable_reflectedB1A2 hμ),
    coefficientTransform_reflectedB1A2 μ hμ]
  ring

/-- Exact Fourier symbol of the literal diagonal B1A2 row of `D u₂`. -/
theorem coefficientTransform_streamGradientTwo_two (μ : ℝ) (hμ : 0 < μ)
    (x : Torus) :
    coefficientTransform (streamGradientKernelTwo μ 2) x =
      (SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x *
        massiveSymbolTorus μ (-x) := by
  change coefficientTransform (fun z => (SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0 + step 1) (reflectedB1A2 μ) z) x = _
  rw [coefficientTransform_mul
    (summable_translatedCoefficient (summable_reflectedB1A2 hμ) _),
    coefficientTransform_translate (summable_reflectedB1A2 hμ),
    coefficientTransform_reflectedB1A2 μ hμ]
  ring

lemma normSq_scaled_b1A2_sub_le (a : ℂ) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (x : Torus) :
    Complex.normSq (a * (massiveSymbolTorus μ x - massiveSymbolTorus ν x)) ≤
      16 * ‖a‖ ^ 2 := by
  have hsub : ‖massiveSymbolTorus μ x - massiveSymbolTorus ν x‖ ≤ 4 := by
    calc
      ‖massiveSymbolTorus μ x - massiveSymbolTorus ν x‖ ≤
          ‖massiveSymbolTorus μ x‖ + ‖massiveSymbolTorus ν x‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add (norm_massiveSymbolTorus_le hμ _)
        (norm_massiveSymbolTorus_le hν _)
      _ = 4 := by norm_num
  calc
    Complex.normSq (a * (massiveSymbolTorus μ x - massiveSymbolTorus ν x)) =
        (‖a‖ * ‖massiveSymbolTorus μ x - massiveSymbolTorus ν x‖) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul]
    _ ≤ (‖a‖ * 4) ^ 2 := by gcongr
    _ = 16 * ‖a‖ ^ 2 := by ring

lemma tendsto_scaled_b1A2_sub_zero (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0))
    (a : ℂ) (x : Torus) :
    Tendsto (fun p : ℕ × ℕ =>
      a * (massiveSymbolTorus (μ p.1) (-x) - massiveSymbolTorus (μ p.2) (-x)))
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(b, 0), fun _p hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(0, b), fun _p hp => hp.2⟩
  have hl : Tendsto (fun p : ℕ × ℕ => massiveSymbolTorus (μ p.1) (-x)) atTop
      (𝓝 (massiveSymbolTorus 0 (-x))) :=
    (tendsto_massiveSymbolTorus_zero_mass_seq μ hμ (-x)).comp hfst
  have hr : Tendsto (fun p : ℕ × ℕ => massiveSymbolTorus (μ p.2) (-x)) atTop
      (𝓝 (massiveSymbolTorus 0 (-x))) :=
    (tendsto_massiveSymbolTorus_zero_mass_seq μ hμ (-x)).comp hsnd
  have hsub : Tendsto (fun p : ℕ × ℕ =>
      massiveSymbolTorus (μ p.1) (-x) - massiveSymbolTorus (μ p.2) (-x))
      atTop (𝓝 (0 : ℂ)) := by
    convert hl.sub hr using 1
    simp
  simpa using tendsto_const_nhds.mul hsub

lemma coefficientTransform_streamGradientTwo_zero_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelTwo μ 0 z -
      streamGradientKernelTwo ν 0 z) x =
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0) x) *
        (massiveSymbolTorus μ (-x) - massiveSymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelTwo hμ 0)
    (summable_streamGradientKernelTwo hν 0),
    coefficientTransform_streamGradientTwo_zero μ hμ,
    coefficientTransform_streamGradientTwo_zero ν hν]
  ring

lemma coefficientTransform_streamGradientTwo_two_sub {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (x : Torus) :
    coefficientTransform (fun z => streamGradientKernelTwo μ 2 z -
      streamGradientKernelTwo ν 2 z) x =
      ((SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
        (massiveSymbolTorus μ (-x) - massiveSymbolTorus ν (-x)) := by
  rw [coefficientTransform_sub (summable_streamGradientKernelTwo hμ 2)
    (summable_streamGradientKernelTwo hν 2),
    coefficientTransform_streamGradientTwo_two μ hμ,
    coefficientTransform_streamGradientTwo_two ν hν]
  ring

/-- Strong mass-zero Cauchy property of the actual east B1A2 row on any vector
carrying the displayed scalar spectral measure. -/
theorem cauchySeq_streamGradientTwo_zero_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelTwo (hμpos n) 0)
    (16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientTwo_zero_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq ((-(SquareIce.Stream.faceScale : ℂ) * character (step 0) x) *
          (massiveSymbolTorus (μ p.1) (-x) - massiveSymbolTorus (μ p.2) (-x))) ≤
          16 * ‖-(SquareIce.Stream.faceScale : ℂ) * character (step 0) x‖ ^ 2 :=
        normSq_scaled_b1A2_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_neg, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b1A2_sub_zero μ hμ
      (-(SquareIce.Stream.faceScale : ℂ) * character (step 0) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientTwo_zero_sub (hμpos p.1) (hμpos p.2) x).symm

/-- The corresponding strong Cauchy property for the diagonal B1A2 row. -/
theorem cauchySeq_streamGradientTwo_two_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    CauchySeq (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V) := by
  apply cauchySeq_convolution_of_spectral D V ν hν _
    (fun n => summable_streamGradientKernelTwo (hμpos n) 2)
    (16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2)
  · intro p x
    rw [coefficientTransform_streamGradientTwo_two_sub (hμpos p.1) (hμpos p.2)]
    calc
      Complex.normSq (((SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) *
          (massiveSymbolTorus (μ p.1) (-x) - massiveSymbolTorus (μ p.2) (-x))) ≤
          16 * ‖(SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x‖ ^ 2 :=
        normSq_scaled_b1A2_sub_le _ (hμpos p.1) (hμpos p.2) (-x)
      _ = 16 * ‖(SquareIce.Stream.faceScale : ℂ)‖ ^ 2 := by
        rw [norm_mul, norm_character_apply, mul_one]
  · intro x
    apply (tendsto_scaled_b1A2_sub_zero μ hμ
      ((SquareIce.Stream.faceScale : ℂ) * character (step 0 + step 1) x) x).congr
    intro p
    exact (coefficientTransform_streamGradientTwo_two_sub (hμpos p.1) (hμpos p.2) x).symm

/-- Existence of a strong physical `L²` mass-zero limit for the east row. -/
theorem exists_strong_massZero_east_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientTwo_zero_spectral D V ν hν μ hμpos hμ)

/-- Existence of the corresponding strong limit for the diagonal row. -/
theorem exists_strong_massZero_diagonal_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ W : phaseH D, Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 W) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_streamGradientTwo_two_spectral D V ν hν μ hμpos hμ)

/-- Chosen strong mass-zero limit of the east row on a fixed spectral vector
and mass sequence. -/
noncomputable def massZeroEastStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_east_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroEastStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 (massZeroEastStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_east_spectral D V ν hν μ hμpos hμ)

/-- The east limit retains the exact physical B1A2 row bound. -/
theorem norm_massZeroEastStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroEastStrongLimit D V ν hν μ hμpos hμ‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroEastStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_zero_L2_of_orderedMikhlin D (hμpos n)) V

/-- Chosen strong mass-zero limit of the diagonal row. -/
noncomputable def massZeroDiagonalStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D :=
  Classical.choose (exists_strong_massZero_diagonal_spectral D V ν hν μ hμpos hμ)

theorem tendsto_massZeroDiagonalStrongLimit (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 (massZeroDiagonalStrongLimit D V ν hν μ hμpos hμ)) :=
  Classical.choose_spec (exists_strong_massZero_diagonal_spectral D V ν hν μ hμpos hμ)

/-- The diagonal limit retains the same physical row bound. -/
theorem norm_massZeroDiagonalStrongLimit_le (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroDiagonalStrongLimit D V ν hν μ hμpos hμ‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖V‖ := by
  apply le_of_tendsto' (tendsto_massZeroDiagonalStrongLimit D V ν hν μ hμpos hμ).norm
  intro n
  exact (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_two_L2_of_orderedMikhlin D (hμpos n)) V

end

end SquareIce.MassiveMultiplier.MassZeroB1A2Strong
