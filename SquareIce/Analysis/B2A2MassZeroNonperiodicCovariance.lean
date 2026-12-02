import SquareIce.Analysis.B2A2MassZeroPeriodicPhaseAction

set_option warningAsError true

/-!
# Nonperiodic translation covariance of the mass-zero B2A2 multiplier

The raw mass-zero B2A2 operator acts on the full nonperiodic lattice
`TwoIndex = Fin 2 → ℤ`.  Multiplication by a Fourier character on the dual
torus therefore defines a raw lattice translation.  We identify this
translation on every delta vector and on every raw `ℓ²` vector, and prove that
it commutes exactly with the literal singular B2A2 multiplier.  The argument
uses only bounded Fourier multiplication and the full raw Hilbert-space
operator; it uses no finite periodic resolution and no summability of the
mass-zero Fourier kernel.

This is a raw-space covariance theorem.  It does not construct a nonperiodic
phase action, prove raw/phase transference, or assert convergence of raw
kernel cutoffs.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

noncomputable local instance b2A2CovarianceMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance b2A2CovarianceHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance b2A2CovarianceProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Multiplication by the lattice Fourier character `χ_a` on dual-torus `L²`.
Under the Fourier basis this is the nonperiodic raw translation by `a`. -/
def characterMultiplication (a : TwoIndex) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (UnitAddTorus.mFourierLp ∞ a)

lemma coeFn_characterMultiplication (a : TwoIndex) (f : TwoL2) :
    ⇑(characterMultiplication a f) =ᵐ[volume]
      fun z => UnitAddTorus.mFourier a z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (UnitAddTorus.mFourierLp ∞ a) f,
    UnitAddTorus.coeFn_mFourierLp ∞ a] with z h hz
  calc
    characterMultiplication a f z = UnitAddTorus.mFourierLp ∞ a z * f z := by
      simpa [characterMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = UnitAddTorus.mFourier a z * f z := congrArg (fun w => w * f z) hz

lemma norm_characterTop_le_one (a : TwoIndex) :
    ‖UnitAddTorus.mFourierLp (∞ : ℝ≥0∞) a‖ ≤ 1 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖UnitAddTorus.mFourierLp (∞ : ℝ≥0∞) a z‖ ≤ 1 := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp ∞ a] with z hz
    calc
      ‖UnitAddTorus.mFourierLp (∞ : ℝ≥0∞) a z‖ =
          ‖UnitAddTorus.mFourier a z‖ := congrArg norm hz
      _ ≤ ‖UnitAddTorus.mFourier a‖ :=
        (UnitAddTorus.mFourier a).norm_coe_le_norm z
      _ = 1 := UnitAddTorus.mFourier_norm
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

lemma norm_characterMultiplication_apply_le (a : TwoIndex) (f : TwoL2) :
    ‖characterMultiplication a f‖ ≤ ‖f‖ := by
  rw [characterMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (UnitAddTorus.mFourierLp ∞ a) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖UnitAddTorus.mFourierLp ∞ a‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖UnitAddTorus.mFourierLp ∞ a‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖UnitAddTorus.mFourierLp ∞ a‖ * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_characterTop_le_one a) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- The character multipliers act diagonally on the Fourier basis, with the
physical displacement retained in the index addition. -/
theorem characterMultiplication_mFourierLp (a m : TwoIndex) :
    characterMultiplication a (UnitAddTorus.mFourierLp 2 m) =
      UnitAddTorus.mFourierLp 2 (a + m) := by
  apply Lp.ext
  filter_upwards [coeFn_characterMultiplication a (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m,
    UnitAddTorus.coeFn_mFourierLp 2 (a + m)] with z h hm hma
  rw [h, hm, hma, UnitAddTorus.mFourier_add]

/-- Bounded Fourier multiplications commute pointwise almost everywhere; in
particular, the singular mass-zero B2A2 symbol covaries with every character. -/
theorem massZeroB2A2TorusMultiplication_character_comm (a : TwoIndex) (f : TwoL2) :
    characterMultiplication a (massZeroB2A2TorusMultiplication f) =
      massZeroB2A2TorusMultiplication (characterMultiplication a f) := by
  apply Lp.ext
  filter_upwards [coeFn_characterMultiplication a (massZeroB2A2TorusMultiplication f),
    coeFn_massZeroB2A2TorusMultiplication f,
    coeFn_massZeroB2A2TorusMultiplication (characterMultiplication a f),
    coeFn_characterMultiplication a f] with z hleft hzero hright hchar
  rw [hleft, hzero, hright, hchar]
  ring

local notation "ℱ" => (HilbertBasis.repr unitTwoFourierBasis)

/-- Raw nonperiodic lattice translation, conjugated from multiplication by the
Fourier character. -/
def rawTranslation (a : TwoIndex) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((characterMultiplication a).comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma rawTranslation_apply_fourier (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    rawTranslation a v = (ℱ) (characterMultiplication a ((ℱ).symm v)) := rfl

lemma norm_rawTranslation_apply_le (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖rawTranslation a v‖ ≤ ‖v‖ := by
  rw [rawTranslation_apply_fourier, (ℱ).norm_map]
  exact (norm_characterMultiplication_apply_le a _).trans_eq ((ℱ).symm.norm_map v)

/-- On a delta at `m`, raw translation produces the delta at `a + m`. -/
theorem rawTranslation_single (a m : TwoIndex) :
    rawTranslation a (lp.single 2 m (1 : ℂ)) = lp.single 2 (a + m) (1 : ℂ) := by
  rw [rawTranslation_apply_fourier, unitTwoFourierBasis.repr_symm_single,
    unitTwoFourierBasis_apply, characterMultiplication_mFourierLp,
    ← unitTwoFourierBasis_apply, unitTwoFourierBasis.repr_self]

/-- Exact full-plane intertwining of the raw singular B2A2 multiplier with
lattice translation, on every raw `ℓ²` vector. -/
theorem rawTranslation_massZeroB2A2MultiplierOperator (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    rawTranslation a (massZeroB2A2MultiplierOperator v) =
      massZeroB2A2MultiplierOperator (rawTranslation a v) := by
  rw [rawTranslation_apply_fourier, massZeroB2A2MultiplierOperator_apply,
    massZeroB2A2MultiplierOperator_apply, rawTranslation_apply_fourier]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [massZeroB2A2TorusMultiplication_character_comm]

/-- The conjugated character is literally spatial translation on arbitrary
raw `ℓ²` vectors, not merely on finite-support inputs. -/
theorem rawTranslation_apply (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    rawTranslation a v n = v (n - a) := by
  let U := rawTranslation a
  let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
  have hv : HasSum (fun m => lp.single 2 m (v m)) v :=
    lp.hasSum_single (by norm_num) v
  have hU : HasSum (fun m => U (lp.single 2 m (v m))) (U v) :=
    hv.map U U.continuous
  have hEval : HasSum (fun m => E (U (lp.single 2 m (v m)))) (E (U v)) :=
    hU.map E E.continuous
  calc
    rawTranslation a v n = ∑' m, E (U (lp.single 2 m (v m))) := hEval.tsum_eq.symm
    _ = ∑' m, (Pi.single (a + m) (v m) : TwoIndex → ℂ) n := by
      apply tsum_congr
      intro m
      have hs : (lp.single (E := fun _ : TwoIndex => ℂ) 2 m (v m)) =
          v m • (lp.single (E := fun _ : TwoIndex => ℂ) 2 m (1 : ℂ)) := by
        simpa using (lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (v m) (1 : ℂ))
      rw [hs, map_smul]
      change v m * rawTranslation a (lp.single 2 m (1 : ℂ)) n = _
      rw [rawTranslation_single]
      simp [Pi.single_apply]
    _ = (Pi.single (a + (n - a)) (v (n - a)) : TwoIndex → ℂ) n := by
      apply tsum_eq_single (n - a)
      intro m hm
      apply Pi.single_eq_of_ne
      intro heq
      apply hm
      rw [heq]
      abel
    _ = v (n - a) := by simp

/-- Pointwise nonperiodic covariance in the original raw coordinates. -/
theorem massZeroB2A2MultiplierOperator_rawTranslation_apply (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    massZeroB2A2MultiplierOperator (rawTranslation a v) n =
      massZeroB2A2MultiplierOperator v (n - a) := by
  rw [← rawTranslation_massZeroB2A2MultiplierOperator, rawTranslation_apply]

/-- Raw convolution by the singular mass-zero kernel is exactly
translation-equivariant on the whole nonperiodic lattice.  The two `tsum`s
are the canonical raw `ℓ²` actions; no absolute summability is assumed. -/
theorem kernelConvolution_periodicB2A2_zero_rawTranslation (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (periodicB2A2Kernel 0) (fun m => v (m - a)) n =
      kernelConvolution (periodicB2A2Kernel 0) (fun m => v m) (n - a) := by
  calc
    kernelConvolution (periodicB2A2Kernel 0) (fun m => v (m - a)) n =
        massZeroB2A2MultiplierOperator (rawTranslation a v) n := by
      rw [← kernelConvolution_periodicB2A2_zero_eq]
      apply tsum_congr
      intro m
      simp only [rawTranslation_apply]
    _ = massZeroB2A2MultiplierOperator v (n - a) :=
      massZeroB2A2MultiplierOperator_rawTranslation_apply a v n
    _ = kernelConvolution (periodicB2A2Kernel 0) (fun m => v m) (n - a) :=
      (kernelConvolution_periodicB2A2_zero_eq v (n - a)).symm

/-- The raw translations form a representation of the additive lattice. -/
theorem rawTranslation_add (a b : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    rawTranslation a (rawTranslation b v) = rawTranslation (a + b) v := by
  ext n
  simp only [rawTranslation_apply]
  have h : n - a - b = n - (a + b) := by abel
  rw [h]

@[simp] theorem rawTranslation_zero
    (v : lp (fun _ : TwoIndex => ℂ) 2) : rawTranslation 0 v = v := by
  ext n
  simp [rawTranslation_apply]

/-- The inverse translation is translation by the negative lattice vector. -/
theorem rawTranslation_neg (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    rawTranslation a (rawTranslation (-a) v) = v := by
  rw [rawTranslation_add, add_neg_cancel, rawTranslation_zero]

/-- The opposite order gives the same inverse identity. -/
theorem rawTranslation_neg_left (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    rawTranslation (-a) (rawTranslation a v) = v := by
  rw [rawTranslation_add, neg_add_cancel, rawTranslation_zero]

/-- Every raw lattice translation is an isometry on the full nonperiodic
`ℓ²` space. -/
theorem norm_rawTranslation (a : TwoIndex)
    (v : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖rawTranslation a v‖ = ‖v‖ := by
  apply le_antisymm (norm_rawTranslation_apply_le a v)
  calc
    ‖v‖ = ‖rawTranslation (-a) (rawTranslation a v)‖ := by rw [rawTranslation_neg_left]
    _ ≤ ‖rawTranslation a v‖ := norm_rawTranslation_apply_le (-a) _

end

end SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance
