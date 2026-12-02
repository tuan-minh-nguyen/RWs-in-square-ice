import SquareIce.Analysis.B2A2MassZeroRawL2
import SquareIce.Analysis.FirstFamilyDualKernel

set_option warningAsError true

/-!
# Exact Hilbert duality for the singular mass-zero B2A2 multiplier

The mass-zero symbol is the literal quotient symbol of `B2A2MassZeroRawL2`,
including its direction-dependent value near the origin.  We do not smooth it
or assume that its Fourier kernel is summable.  Basis pairing identifies the
Hilbert adjoint with the reversed-conjugate kernel on every raw `ℓ²` vector.
Consequently the dual raw convolution has the same contraction bound and an
exact global pairing identity.

This is a raw-space endpoint.  It does not construct a phase-action operator,
prove raw/phase norm convergence, or supply augmented-action transference.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroDuality

noncomputable section

open SquareIce.MassiveMultiplier Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Conjugation of the literal singular mass-zero symbol on the Fourier side. -/
def massZeroAdjointB2A2SymbolTorus (z : TwoTorus) : ℂ :=
  conj (b2A2SymbolTorus 0 z)

/-- The raw-space dual kernel, with the displacement reversal made explicit. -/
def massZeroAdjointB2A2Kernel (k : TwoIndex) : ℂ :=
  conj (periodicB2A2Kernel 0 (-k))

/-- The reversed-conjugate kernel consists of Fourier coefficients of the
conjugate of precisely the same discontinuous mass-zero symbol. -/
theorem massZeroAdjointB2A2Kernel_eq_mFourierCoeff (k : TwoIndex) :
    massZeroAdjointB2A2Kernel k =
      UnitAddTorus.mFourierCoeff massZeroAdjointB2A2SymbolTorus k := by
  unfold massZeroAdjointB2A2Kernel massZeroAdjointB2A2SymbolTorus
    periodicB2A2Kernel UnitAddTorus.mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [neg_neg, smul_eq_mul, map_mul, UnitAddTorus.mFourier_neg]

/-- Matrix coefficients of the actual Hilbert adjoint.  No summability or
positive-mass hypothesis is needed: the raw zero-mass multiplier is already
defined on the whole Hilbert space. -/
theorem massZeroB2A2MultiplierOperator_adjoint_single (n m : TwoIndex) :
    massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ)) n =
      massZeroAdjointB2A2Kernel (n - m) := by
  calc
    massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ)) n =
        inner ℂ (lp.single 2 n (1 : ℂ))
          (massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ))) := by
      rw [lp.inner_single_left, RCLike.inner_apply]
      simp
    _ = inner ℂ (massZeroB2A2MultiplierOperator (lp.single 2 n (1 : ℂ)))
          (lp.single 2 m (1 : ℂ)) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (massZeroB2A2MultiplierOperator (lp.single 2 n (1 : ℂ)) m) := by
      rw [lp.inner_single_right, RCLike.inner_apply]
      simp
    _ = conj (periodicB2A2Kernel 0 (m - n)) := by
      rw [massZeroB2A2MultiplierOperator_single]
    _ = massZeroAdjointB2A2Kernel (n - m) := by
      unfold massZeroAdjointB2A2Kernel
      congr 2
      abel

/-- The adjoint preserves the sharp raw `ℓ²` contraction bound. -/
theorem norm_massZeroB2A2MultiplierOperator_adjoint_le_one :
    ‖massZeroB2A2MultiplierOperator.adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_massZeroB2A2MultiplierOperator_le_one

/-- On all of raw `ℓ²`, the reversed-conjugate kernel convolution is literally
the Hilbert adjoint.  The sum is the canonical `ℓ²` basis expansion, not an
assertion that the kernel itself belongs to `ℓ¹`. -/
theorem kernelConvolution_massZeroAdjointB2A2_eq
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution massZeroAdjointB2A2Kernel (fun m => a m) n =
      massZeroB2A2MultiplierOperator.adjoint a n := by
  let T := massZeroB2A2MultiplierOperator.adjoint
  let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
  have ha := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) a
  have hT := ha.map T (ContinuousLinearMap.continuous T)
  have hEval := hT.map E (ContinuousLinearMap.continuous E)
  calc
    kernelConvolution massZeroAdjointB2A2Kernel (fun m => a m) n =
        ∑' m, E (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      have hs : (lp.single 2 m (a m) : lp (fun _ : TwoIndex => ℂ) 2) =
          a m • (lp.single 2 m (1 : ℂ) : lp (fun _ : TwoIndex => ℂ) 2) := by
        simpa using (lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ))
      change massZeroAdjointB2A2Kernel (n - m) * a m =
        E (T (lp.single 2 m (a m)))
      rw [hs, map_smul]
      change massZeroAdjointB2A2Kernel (n - m) * a m =
        a m * T (lp.single 2 m (1 : ℂ)) n
      rw [show T (lp.single 2 m (1 : ℂ)) n = massZeroAdjointB2A2Kernel (n - m) from
        massZeroB2A2MultiplierOperator_adjoint_single n m]
      ring
    _ = E (T a) := hEval.tsum_eq
    _ = massZeroB2A2MultiplierOperator.adjoint a n := rfl

/-- Exact global quadratic-form compatibility: testing against a canonical
basis vector produces the conjugate output coefficient, while the adjoint
vector has the explicit reversed-conjugate convolution formula. -/
theorem inner_massZeroB2A2MultiplierOperator_single_right
    (a : lp (fun _ : TwoIndex => ℂ) 2) (m : TwoIndex) :
    inner ℂ a (massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ))) =
      conj (massZeroB2A2MultiplierOperator a m) := by
  calc
    inner ℂ a (massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ))) =
        inner ℂ (massZeroB2A2MultiplierOperator a) (lp.single 2 m (1 : ℂ)) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (massZeroB2A2MultiplierOperator a m) := by
      rw [lp.inner_single_right, RCLike.inner_apply]
      simp

/-- The dual estimate applied to an arbitrary raw vector, without changing to
a phase-carrier norm. -/
theorem norm_massZeroB2A2MultiplierOperator_adjoint_apply_le
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖massZeroB2A2MultiplierOperator.adjoint a‖ ≤ ‖a‖ := by
  simpa using massZeroB2A2MultiplierOperator.adjoint.le_of_opNorm_le
    norm_massZeroB2A2MultiplierOperator_adjoint_le_one a

/-- Measure-theoretic raw strong `(2,2)` interface for the dual convolution,
with the same constant one.  This is the input shape used by phase-action
transference; no phase summability hypothesis is supplied here. -/
theorem hasStrongType_two_kernelConvolution_massZeroAdjointB2A2_zero :
    HasStrongType (kernelConvolution massZeroAdjointB2A2Kernel) 2 2
      Measure.count Measure.count 1 := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := massZeroB2A2MultiplierOperator.adjoint
  have hconv : kernelConvolution massZeroAdjointB2A2Kernel f =
      (T v : TwoIndex → ℂ) := by
    funext n
    rw [show f = fun m => v m from (coe_memLpTwoToLp hf).symm]
    exact kernelConvolution_massZeroAdjointB2A2_eq v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm_out : eLpNorm (kernelConvolution massZeroAdjointB2A2Kernel f) 2
      Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_ofNat]
  have hTC : ‖T v‖ ≤ ‖v‖ := norm_massZeroB2A2MultiplierOperator_adjoint_apply_le v
  have hreal : ‖T v‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (T v)]
  have he := ENNReal.ofReal_le_ofReal hreal
  calc
    eLpNorm (kernelConvolution massZeroAdjointB2A2Kernel f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) := he
    _ = (((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 Measure.count) ^ 2 := by
      rw [mul_pow, hnorm_in]
      calc
        ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) =
            ENNReal.ofReal ((1 : ℝ) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          exact ENNReal.ofReal_mul (sq_nonneg 1)
        _ = (((1 : ℝ≥0) : ℝ≥0∞) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          norm_num

end

end SquareIce.MassiveMultiplier.MassZeroDuality
