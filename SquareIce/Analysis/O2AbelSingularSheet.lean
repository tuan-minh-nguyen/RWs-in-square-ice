import SquareIce.Analysis.SingularSheetRawPhaseDictionary
import SquareIce.Analysis.SecondFamilyMassZeroScalarStrong
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Abel regularization of the singular reciprocal sheet

The kernel `r^|n| / n` is summable for `0 ≤ r < 1`.  Its two-sided Fourier
symbol is a difference of complex logarithms, uniformly bounded by `2π`.
At `r = 1` it recovers the literal reciprocal kernel.  This module keeps the
nonperiodic stationary action and its spectral measures throughout; it makes
no assertion about raw operator-norm convergence.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.AbelSingularSheet

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open SquareIce SquareIce.InfiniteVolume MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong

noncomputable section

/-- The Abel-damped reciprocal kernel; the removable zero remains zero. -/
def abelReciprocalKernel (r : ℝ) (n : ℤ) : ℂ :=
  (r : ℂ) ^ n.natAbs * (reciprocalKernel n : ℂ)

/-- The same kernel evaluated against a general unit character. -/
def abelReciprocalCharacter (r : ℝ) (e : ℂ) (n : ℤ) : ℂ :=
  abelReciprocalKernel r n * e ^ n

/-- The exact odd Fourier symbol `log(1-r e⁻¹) - log(1-r e)`. -/
def abelSymbol (r : ℝ) (e : ℂ) : ℂ :=
  Complex.log (1 - (r : ℂ) * e⁻¹) - Complex.log (1 - (r : ℂ) * e)

private lemma norm_abel_ofReal_mul_char (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) : ‖(r : ℂ) * e‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, he, mul_one]
  exact hr1

private lemma abelReciprocalCharacter_nat_eq (r : ℝ) (e : ℂ) (n : ℕ) :
    abelReciprocalCharacter r e (n : ℤ) = ((r : ℂ) * e) ^ n / (n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [abelReciprocalCharacter, abelReciprocalKernel]
  · simp only [abelReciprocalCharacter, abelReciprocalKernel, Int.natAbs_natCast,
      reciprocalKernel_of_ne_zero (by exact_mod_cast hn : (n : ℤ) ≠ 0),
      zpow_natCast, mul_pow]
    push_cast
    field_simp

private lemma abelReciprocalCharacter_negSucc_eq (r : ℝ) (e : ℂ) (n : ℕ) :
    abelReciprocalCharacter r e (-((n : ℤ) + 1)) =
      -(((r : ℂ) * e⁻¹) ^ (n + 1) / ((n : ℂ) + 1)) := by
  have hn : -((n : ℤ) + 1) ≠ 0 := by omega
  have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by
    rw [show -((n : ℤ) + 1) = Int.negSucc n by omega]
    exact Int.natAbs_negSucc n
  have hz : e ^ (-((n : ℤ) + 1)) = (e⁻¹) ^ (n + 1) := by
    rw [show -((n : ℤ) + 1) = Int.negSucc n by omega, zpow_negSucc, inv_pow]
  simp only [abelReciprocalCharacter, abelReciprocalKernel,
    reciprocalKernel_of_ne_zero hn, habs, hz, mul_pow]
  push_cast
  field_simp

/-- Positive frequencies sum to the negative logarithm on the forward character. -/
theorem hasSum_abelReciprocalCharacter_nat (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) :
    HasSum (fun n : ℕ => abelReciprocalCharacter r e (n : ℤ))
      (-Complex.log (1 - (r : ℂ) * e)) := by
  have h := Complex.hasSum_taylorSeries_neg_log (norm_abel_ofReal_mul_char r hr0 hr1 e he)
  exact h.congr_fun fun n => abelReciprocalCharacter_nat_eq r e n

/-- Negative frequencies sum to the logarithm on the inverse character. -/
theorem hasSum_abelReciprocalCharacter_negSucc (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) :
    HasSum (fun n : ℕ => abelReciprocalCharacter r e (-((n : ℤ) + 1)))
      (Complex.log (1 - (r : ℂ) * e⁻¹)) := by
  have hnorm : ‖(r : ℂ) * e⁻¹‖ < 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, he] using
      norm_abel_ofReal_mul_char r hr0 hr1 e he
  have h := (Complex.hasSum_taylorSeries_neg_log' hnorm).neg
  simp only [neg_neg] at h
  exact h.congr_fun fun n => abelReciprocalCharacter_negSucc_eq r e n

/-- The full two-sided Abel sum has the exact logarithmic symbol. -/
theorem hasSum_abelReciprocalCharacter (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) :
    HasSum (abelReciprocalCharacter r e) (abelSymbol r e) := by
  have h := HasSum.of_nat_of_neg_add_one
    (hasSum_abelReciprocalCharacter_nat r hr0 hr1 e he)
    (hasSum_abelReciprocalCharacter_negSucc r hr0 hr1 e he)
  simpa only [abelSymbol, sub_eq_add_neg, add_comm] using h

/-- Every Abel-weighted character series is absolutely summable. -/
theorem summable_abelReciprocalCharacter (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) : Summable (abelReciprocalCharacter r e) :=
  (hasSum_abelReciprocalCharacter r hr0 hr1 e he).summable

private lemma conj_eq_inv_of_norm_one {e : ℂ} (he : ‖e‖ = 1) : conj e = e⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, he]
  norm_num

private lemma norm_one_sub_abel_inv (r : ℝ) (e : ℂ) (he : ‖e‖ = 1) :
    ‖1 - (r : ℂ) * e⁻¹‖ = ‖1 - (r : ℂ) * e‖ := by
  have hc : conj (1 - (r : ℂ) * e⁻¹) = 1 - (r : ℂ) * e := by
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, map_inv₀]
    rw [conj_eq_inv_of_norm_one he]
    simp
  simpa only [norm_conj] using congrArg norm hc

/-- The logarithmic symbol is purely imaginary at every unit character. -/
theorem abelSymbol_re (r : ℝ) (e : ℂ) (he : ‖e‖ = 1) : (abelSymbol r e).re = 0 := by
  simp only [abelSymbol, Complex.sub_re, Complex.log_re]
  rw [norm_one_sub_abel_inv r e he, sub_self]

/-- Uniform bound independent of the Abel parameter and the frequency. -/
theorem norm_abelSymbol_le (r : ℝ) (e : ℂ) (he : ‖e‖ = 1) :
    ‖abelSymbol r e‖ ≤ 2 * Real.pi := by
  have hre := abelSymbol_re r e he
  have hsq : ‖abelSymbol r e‖ ^ 2 = (abelSymbol r e).im * (abelSymbol r e).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
    ring
  have hlo : -2 * Real.pi < (abelSymbol r e).im := by
    simp only [abelSymbol, Complex.sub_im]
    linarith [Complex.neg_pi_lt_log_im (1 - (r : ℂ) * e⁻¹),
      Complex.log_im_le_pi (1 - (r : ℂ) * e)]
  have hhi : (abelSymbol r e).im < 2 * Real.pi := by
    simp only [abelSymbol, Complex.sub_im]
    linarith [Complex.neg_pi_lt_log_im (1 - (r : ℂ) * e),
      Complex.log_im_le_pi (1 - (r : ℂ) * e⁻¹)]
  nlinarith [norm_nonneg (abelSymbol r e), Real.pi_pos]

/-- Abel regularization on the literal zero-row reciprocal sheet. -/
def abelSheetKernel (r : ℝ) (z : TwoIndex) : ℂ :=
  (r : ℂ) ^ (z 0).natAbs * reciprocalSheetKernel z

@[simp] theorem abelSheetKernel_one : abelSheetKernel 1 = reciprocalSheetKernel := by
  funext z
  simp [abelSheetKernel]

private lemma abelSheetKernel_sheetPoint (r : ℝ) (x : ℤ) :
    abelSheetKernel r (sheetPoint x 0) = abelReciprocalKernel r x := by
  simp [abelSheetKernel, abelReciprocalKernel, reciprocalSheetKernel, sheetPoint]

private lemma abelSheetKernel_eq_zero_of_second_ne_zero (r : ℝ) {z : TwoIndex}
    (hz : z 1 ≠ 0) : abelSheetKernel r z = 0 := by
  simp [abelSheetKernel, reciprocalSheetKernel, hz]

private lemma abelSheetKernel_range_hasSum (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) (F : TwoIndex → ℂ)
    (hF : ∀ x : ℤ, F (sheetPoint x 0) = e ^ x) :
    HasSum (fun z : Set.range (fun x : ℤ => sheetPoint x 0) =>
      abelSheetKernel r z * F z) (abelSymbol r e) := by
  let i : ℤ → TwoIndex := fun x => sheetPoint x 0
  have hi : Function.Injective i := by
    intro x y hxy
    have h := congrFun hxy 0
    exact h
  apply (Function.Injective.hasSum_range_iff
    (f := fun z => abelSheetKernel r z * F z) hi).mpr
  have hbase := hasSum_abelReciprocalCharacter r hr0 hr1 e he
  apply hbase.congr_fun
  intro x
  simp only [Function.comp_def, i, abelSheetKernel_sheetPoint,
    abelReciprocalCharacter, hF]

/-- A character-compatible sheet sum has the same log symbol. -/
theorem hasSum_abelSheetKernel_mul_character (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (e : ℂ) (he : ‖e‖ = 1) (F : TwoIndex → ℂ)
    (hF : ∀ x : ℤ, F (sheetPoint x 0) = e ^ x) :
    HasSum (fun z => abelSheetKernel r z * F z) (abelSymbol r e) := by
  have hsub := abelSheetKernel_range_hasSum r hr0 hr1 e he F hF
  change HasSum ((fun z => abelSheetKernel r z * F z) ∘ Subtype.val) (abelSymbol r e) at hsub
  have hind := hasSum_subtype_iff_indicator.mp hsub
  have heq : (Set.range (fun x : ℤ => sheetPoint x 0)).indicator
      (fun z => abelSheetKernel r z * F z) =
      (fun z => abelSheetKernel r z * F z) := by
    funext z
    by_cases hz : z ∈ Set.range (fun x : ℤ => sheetPoint x 0)
    · simp [Set.indicator_of_mem hz]
    · have hsecond : z 1 ≠ 0 := by
        intro hsecond
        apply hz
        refine ⟨z 0, ?_⟩
        funext j
        fin_cases j <;> simp [sheetPoint, hsecond]
      simp [Set.indicator, hz, abelSheetKernel_eq_zero_of_second_ne_zero r hsecond]
  rwa [heq] at hind

/-- Every Abel sheet kernel is summable. -/
theorem summable_abelSheetKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (abelSheetKernel r) := by
  have h := hasSum_abelSheetKernel_mul_character r hr0 hr1 1 (by simp)
    (fun _ => 1) (by simp)
  simpa using h.summable

/-- The physical square-lattice coefficient sequence induced by the sheet. -/
def abelSheetLatticeKernel (r : ℝ) : Lattice → ℂ := fun z =>
  abelSheetKernel r ((finTwoArrowEquiv ℤ).symm z)

/-- Summability transports unchanged along the native two-index equivalence. -/
theorem summable_abelSheetLatticeKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (abelSheetLatticeKernel r) := by
  exact (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_abelSheetKernel r hr0 hr1)

private lemma mFourier_sheetPoint_zero (x : Torus) (k : ℤ) :
    UnitAddTorus.mFourier (sheetPoint k 0) x = (fourier 1 (x 0)) ^ k := by
  simp only [UnitAddTorus.mFourier, sheetPoint, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_zero, mul_one]
  simp only [fourier_apply, one_zsmul, ContinuousMap.coe_mk, toCircle_zsmul,
    Circle.coe_zpow]

/-- Exact nonperiodic symbol of the physical Abel sheet coefficients. -/
theorem coefficientTransform_abelSheetLatticeKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x : Torus) :
    coefficientTransform (abelSheetLatticeKernel r) x = abelSymbol r (fourier 1 (x 0)) := by
  rw [coefficientTransform_apply (summable_abelSheetLatticeKernel r hr0 hr1) x]
  calc
    (∑' z : Lattice, abelSheetLatticeKernel r z * character z x) =
        ∑' n : TwoIndex, abelSheetKernel r n * UnitAddTorus.mFourier n x := by
      exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun n =>
        abelSheetKernel r n * UnitAddTorus.mFourier n x)
    _ = abelSymbol r (fourier 1 (x 0)) := by
      exact (hasSum_abelSheetKernel_mul_character r hr0 hr1 (fourier 1 (x 0))
        (Circle.norm_coe _) (fun n => UnitAddTorus.mFourier n x) (fun k =>
          mFourier_sheetPoint_zero x k)).tsum_eq

private lemma coefficientTransform_abelSheetLatticeKernel_sub (r s : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1) (hs0 : 0 ≤ s) (hs : s < 1) (x : Torus) :
    coefficientTransform (fun z => abelSheetLatticeKernel r z - abelSheetLatticeKernel s z) x =
      abelSymbol r (fourier 1 (x 0)) - abelSymbol s (fourier 1 (x 0)) := by
  rw [coefficientTransform_sub (summable_abelSheetLatticeKernel r hr0 hr)
    (summable_abelSheetLatticeKernel s hs0 hs),
    coefficientTransform_abelSheetLatticeKernel r hr0 hr,
    coefficientTransform_abelSheetLatticeKernel s hs0 hs]

private lemma one_sub_mem_slitPlane_of_unit_ne_one {e : ℂ} (he : ‖e‖ = 1)
    (hne : e ≠ 1) : 1 - e ∈ Complex.slitPlane := by
  have hsq : e.re * e.re + e.im * e.im = 1 := by
    have hn : Complex.normSq e = 1 := by
      rw [Complex.normSq_eq_norm_sq, he]
      norm_num
    simpa only [Complex.normSq_apply, pow_two] using hn
  by_cases him : e.im = 0
  · have hre : e.re = 1 ∨ e.re = -1 := by
      have hsquare : |e.re| ^ 2 = 1 ^ 2 := by
        rw [sq_abs, one_pow]
        simpa [him, pow_two] using hsq
      have habs : |e.re| = 1 :=
        (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsquare
      exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs
    rcases hre with hre | hre
    · exfalso
      apply hne
      apply Complex.ext <;> simp [hre, him]
    · apply Complex.mem_slitPlane_iff.mpr
      left
      simp [hre]
  · apply Complex.mem_slitPlane_iff.mpr
    right
    simp [him]

private lemma one_sub_inv_mem_slitPlane_of_unit_ne_one {e : ℂ} (he : ‖e‖ = 1)
    (hne : e ≠ 1) : 1 - e⁻¹ ∈ Complex.slitPlane := by
  have hneinv : e⁻¹ ≠ 1 := by
    intro hi
    apply hne
    have h := congrArg Inv.inv hi
    simpa using h
  have heinv : ‖e⁻¹‖ = 1 := by simp [he]
  exact one_sub_mem_slitPlane_of_unit_ne_one heinv hneinv

/-- Pointwise convergence of the Abel symbol at the singular parameter. -/
theorem tendsto_abelSymbol_at_one (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)
    ) (e : ℂ) (he : ‖e‖ = 1) :
    Tendsto (fun n => abelSymbol (r n) e) atTop (𝓝 (abelSymbol 1 e)) := by
  by_cases hne : e = 1
  · subst e
    simp [abelSymbol]
  · have hrC : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hf : Tendsto (fun n => (r n : ℂ) * e) atTop (𝓝 ((1 : ℂ) * e)) :=
      hrC.mul_const e
    have hs : Tendsto (fun n => 1 - (r n : ℂ) * e) atTop (𝓝 (1 - (1 : ℂ) * e)) :=
      tendsto_const_nhds.sub hf
    have hlog : Tendsto (fun n => Complex.log (1 - (r n : ℂ) * e)) atTop
        (𝓝 (Complex.log (1 - 1 * e))) := by
      apply hs.clog
      simpa only [one_mul] using one_sub_mem_slitPlane_of_unit_ne_one he hne
    have hfi : Tendsto (fun n => (r n : ℂ) * e⁻¹) atTop (𝓝 ((1 : ℂ) * e⁻¹)) :=
      hrC.mul_const e⁻¹
    have hsi : Tendsto (fun n => 1 - (r n : ℂ) * e⁻¹) atTop
        (𝓝 (1 - (1 : ℂ) * e⁻¹)) := tendsto_const_nhds.sub hfi
    have hlogi : Tendsto (fun n => Complex.log (1 - (r n : ℂ) * e⁻¹)) atTop
        (𝓝 (Complex.log (1 - 1 * e⁻¹))) := by
      apply hsi.clog
      simpa only [one_mul] using one_sub_inv_mem_slitPlane_of_unit_ne_one he hne
    simpa [abelSymbol] using hlogi.sub hlog

private lemma cauchySeq_abelSymbol_sub (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 1)
    ) (e : ℂ) (he : ‖e‖ = 1) :
    Tendsto (fun p : ℕ × ℕ => abelSymbol (r p.1) e - abelSymbol (r p.2) e)
      atTop (𝓝 0) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(b, 0), fun _p hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨(0, b), fun _p hp => hp.2⟩
  have hl := (tendsto_abelSymbol_at_one r hr e he).comp hfst
  have hrr := (tendsto_abelSymbol_at_one r hr e he).comp hsnd
  simpa using hl.sub hrr

/-- Strong spectral Cauchy convergence on the genuine augmented action. -/
theorem cauchySeq_convolution_abelSheetLatticeKernel (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) :
    CauchySeq (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V) := by
  apply cauchySeq_convolution_of_spectral D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) _
    (fun n => summable_abelSheetLatticeKernel (r n) (hr0 n) (hr1 n))
    (16 * Real.pi ^ 2)
  · intro p x
    rw [coefficientTransform_abelSheetLatticeKernel_sub (r p.1) (r p.2)
      (hr0 p.1) (hr1 p.1) (hr0 p.2) (hr1 p.2), Complex.normSq_eq_norm_sq]
    have hb : ‖abelSymbol (r p.1) (fourier 1 (x 0)) -
        abelSymbol (r p.2) (fourier 1 (x 0))‖ ≤ 4 * Real.pi := by
      calc
        _ ≤ ‖abelSymbol (r p.1) (fourier 1 (x 0))‖ +
            ‖abelSymbol (r p.2) (fourier 1 (x 0))‖ := norm_sub_le _ _
        _ ≤ 2 * Real.pi + 2 * Real.pi := add_le_add
          (norm_abelSymbol_le _ _ (Circle.norm_coe _))
          (norm_abelSymbol_le _ _ (Circle.norm_coe _))
        _ = 4 * Real.pi := by ring
    nlinarith [norm_nonneg (abelSymbol (r p.1) (fourier 1 (x 0)) -
      abelSymbol (r p.2) (fourier 1 (x 0))), Real.pi_pos]
  · intro x
    apply (cauchySeq_abelSymbol_sub r hr (fourier 1 (x 0)) (Circle.norm_coe _)).congr
    intro p
    exact (coefficientTransform_abelSheetLatticeKernel_sub (r p.1) (r p.2)
      (hr0 p.1) (hr1 p.1) (hr0 p.2) (hr1 p.2) x).symm

/-- Differences of two admissible Abel approximations vanish in physical `L²`. -/
theorem tendsto_convolution_abelSheetLatticeKernel_sub (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1))
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hs : Tendsto s atTop (𝓝 1)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V -
      convolutionOperator D 2 (abelSheetLatticeKernel (s n)) V) atTop (𝓝 0) := by
  let K : ℕ → Lattice → ℂ := fun n z =>
    abelSheetLatticeKernel (r n) z - abelSheetLatticeKernel (s n) z
  have hK (n : ℕ) : Summable (K n) :=
    (summable_abelSheetLatticeKernel (r n) (hr0 n) (hr1 n)).sub
      (summable_abelSheetLatticeKernel (s n) (hs0 n) (hs1 n))
  apply (tendsto_convolution_zero_of_spectral D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) K hK (16 * Real.pi ^ 2) ?_ ?_).congr'
  · filter_upwards with n
    exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_sub D 2 (summable_abelSheetLatticeKernel (r n) (hr0 n) (hr1 n))
        (summable_abelSheetLatticeKernel (s n) (hs0 n) (hs1 n)))
  · intro p x
    rw [show K p = fun z => abelSheetLatticeKernel (r p) z - abelSheetLatticeKernel (s p) z from rfl,
      coefficientTransform_abelSheetLatticeKernel_sub (r p) (s p)
        (hr0 p) (hr1 p) (hs0 p) (hs1 p), Complex.normSq_eq_norm_sq]
    have hb : ‖abelSymbol (r p) (fourier 1 (x 0)) - abelSymbol (s p) (fourier 1 (x 0))‖ ≤
        4 * Real.pi := by
      calc
        _ ≤ ‖abelSymbol (r p) (fourier 1 (x 0))‖ +
            ‖abelSymbol (s p) (fourier 1 (x 0))‖ := norm_sub_le _ _
        _ ≤ 2 * Real.pi + 2 * Real.pi := add_le_add
          (norm_abelSymbol_le _ _ (Circle.norm_coe _))
          (norm_abelSymbol_le _ _ (Circle.norm_coe _))
        _ = 4 * Real.pi := by ring
    nlinarith [norm_nonneg (abelSymbol (r p) (fourier 1 (x 0)) -
      abelSymbol (s p) (fourier 1 (x 0))), Real.pi_pos]
  · intro x
    have hlim : Tendsto (fun n => abelSymbol (r n) (fourier 1 (x 0)) -
        abelSymbol (s n) (fourier 1 (x 0))) atTop (𝓝 0) := by
      have hleft := tendsto_abelSymbol_at_one r hr (fourier 1 (x 0)) (Circle.norm_coe _)
      have hright := tendsto_abelSymbol_at_one s hs (fourier 1 (x 0)) (Circle.norm_coe _)
      simpa using hleft.sub hright
    apply hlim.congr
    intro n
    exact (coefficientTransform_abelSheetLatticeKernel_sub (r n) (s n)
      (hr0 n) (hr1 n) (hs0 n) (hs1 n) x).symm

/-- The total scalar spectral mass is exactly the vector's squared norm. -/
private lemma measureReal_univ_vectorSpectralMeasure_abel (D : StationaryModel) (V : phaseH D) :
    (vectorSpectralMeasure D V).real Set.univ = ‖V‖ ^ 2 := by
  have h := vectorSpectralMeasure_moments D V 0
  have hre := congrArg Complex.re h
  simp only [translateLp_zero] at hre
  have hself : (inner ℂ V V).re = ‖V‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hself] at hre
  simpa only [character_zero, translateLp_zero, integral_const,
    Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
    Measure.real] using hre

/-- Every Abel convolution has the same physical `L²` vector bound `2π`. -/
theorem norm_convolution_abelSheetLatticeKernel_le (D : StationaryModel)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (V : phaseH D) :
    ‖convolutionOperator D 2 (abelSheetLatticeKernel r) V‖ ≤ 2 * Real.pi * ‖V‖ := by
  have hmass := measureReal_univ_vectorSpectralMeasure_abel D V
  have hm : MemLp (coefficientTransform (abelSheetLatticeKernel r)) 2
      (vectorSpectralMeasure D V) := by
    apply MemLp.of_bound (coefficientTransform (abelSheetLatticeKernel r)).continuous.aestronglyMeasurable
      (2 * Real.pi)
    exact ae_of_all _ fun x => by
      rw [coefficientTransform_abelSheetLatticeKernel r hr0 hr1]
      exact norm_abelSymbol_le _ _ (Circle.norm_coe _)
  have hi : Integrable (fun x => Complex.normSq (coefficientTransform (abelSheetLatticeKernel r) x))
      (vectorSpectralMeasure D V) := by
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [Complex.normSq_eq_norm_sq] using hi
  have hb (x : Torus) : Complex.normSq (coefficientTransform (abelSheetLatticeKernel r) x) ≤
      (2 * Real.pi) ^ 2 := by
    rw [coefficientTransform_abelSheetLatticeKernel r hr0 hr1, Complex.normSq_eq_norm_sq]
    have h := norm_abelSymbol_le r (fourier 1 (x 0)) (Circle.norm_coe _)
    nlinarith [norm_nonneg (abelSymbol r (fourier 1 (x 0))), Real.pi_pos]
  have hsq : ‖convolutionOperator D 2 (abelSheetLatticeKernel r) V‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ‖V‖ ^ 2 := by
    rw [norm_convolution_sq_eq_integral_normSq D V (vectorSpectralMeasure D V)
      (vectorSpectralMeasure_moments D V) (summable_abelSheetLatticeKernel r hr0 hr1)]
    calc
      (∫ x, Complex.normSq (coefficientTransform (abelSheetLatticeKernel r) x)
          ∂vectorSpectralMeasure D V) ≤ ∫ _x : Torus, (2 * Real.pi) ^ 2 ∂vectorSpectralMeasure D V :=
        integral_mono_ae hi (integrable_const _) (ae_of_all _ hb)
      _ = (2 * Real.pi) ^ 2 * ‖V‖ ^ 2 := by simp [integral_const, hmass, mul_comm]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (norm_nonneg V))).mp
  calc
    ‖convolutionOperator D 2 (abelSheetLatticeKernel r) V‖ ^ 2 ≤
        (2 * Real.pi) ^ 2 * ‖V‖ ^ 2 := hsq
    _ = (2 * Real.pi * ‖V‖) ^ 2 := by ring

/-- The chosen strong limit on a fixed observable and Abel sequence. -/
noncomputable def abelSheetStrongLimit (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) : phaseH D :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (cauchySeq_convolution_abelSheetLatticeKernel D r hr0 hr1 hr V))

/-- Sharp Abel cutoffs converge strongly to the chosen vector in physical `L²`. -/
theorem tendsto_abelSheetStrongLimit (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V)
      atTop (𝓝 (abelSheetStrongLimit D r hr0 hr1 hr V)) := by
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete
    (cauchySeq_convolution_abelSheetLatticeKernel D r hr0 hr1 hr V))

/-- The fixed-vector strong limit retains the uniform `2π` bound. -/
theorem norm_abelSheetStrongLimit_le (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) :
    ‖abelSheetStrongLimit D r hr0 hr1 hr V‖ ≤ 2 * Real.pi * ‖V‖ := by
  apply le_of_tendsto' (tendsto_abelSheetStrongLimit D r hr0 hr1 hr V).norm
  intro n
  exact norm_convolution_abelSheetLatticeKernel_le D (r n) (hr0 n) (hr1 n) V

/-- Pointwise limit map in the product topology needed for the global construction. -/
def abelSheetPointwise (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) : phaseH D → phaseH D :=
  fun V => abelSheetStrongLimit D r hr0 hr1 hr V

/-- Strong convergence at every vector in the product topology. -/
theorem tendsto_abelSheetPointwise (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n V => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V)
      atTop (𝓝 (abelSheetPointwise D r hr0 hr1 hr)) := by
  apply tendsto_pi_nhds.mpr
  intro V
  exact tendsto_abelSheetStrongLimit D r hr0 hr1 hr V

/-- The global continuous-linear singular-sheet operator on the physical action. -/
def abelSingularSheetGlobal (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) : phaseH D →L[ℂ] phaseH D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (abelSheetPointwise D r hr0 hr1 hr)
    (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)))
    (tendsto_abelSheetPointwise D r hr0 hr1 hr)
    (isBounded_iff_forall_norm_le.mpr ⟨2 * Real.pi, by
      intro A hA
      obtain ⟨n, rfl⟩ := hA
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro V
      exact norm_convolution_abelSheetLatticeKernel_le D (r n) (hr0 n) (hr1 n) V⟩)

/-- The Abel approximants converge strongly to the single global operator. -/
theorem tendsto_abelSingularSheetGlobal_apply (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V)
      atTop (𝓝 (abelSingularSheetGlobal D r hr0 hr1 hr V)) := by
  exact (tendsto_pi_nhds.mp (tendsto_abelSheetPointwise D r hr0 hr1 hr)) V

/-- The completed operator is independent of the admissible Abel sequence. -/
theorem abelSingularSheetGlobal_eq (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1))
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hs : Tendsto s atTop (𝓝 1)) :
    abelSingularSheetGlobal D r hr0 hr1 hr = abelSingularSheetGlobal D s hs0 hs1 hs := by
  apply ContinuousLinearMap.ext
  intro V
  have hleft := tendsto_abelSingularSheetGlobal_apply D r hr0 hr1 hr V
  have hright := tendsto_abelSingularSheetGlobal_apply D s hs0 hs1 hs V
  have hzero := tendsto_convolution_abelSheetLatticeKernel_sub D r hr0 hr1 hr
    s hs0 hs1 hs V
  have hsum := hzero.add hright
  have hleft' : Tendsto (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V)
      atTop (𝓝 (abelSingularSheetGlobal D s hs0 hs1 hs V)) := by
    simpa only [zero_add, sub_add_cancel] using hsum
  exact tendsto_nhds_unique hleft hleft'

/-- Uniform physical operator-norm bound of the completed singular sheet. -/
theorem norm_abelSingularSheetGlobal_le (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) :
    ‖abelSingularSheetGlobal D r hr0 hr1 hr‖ ≤ 2 * Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro V
  exact norm_abelSheetStrongLimit_le D r hr0 hr1 hr V

/-- The completed operator commutes with the exact augmented lattice translation. -/
theorem abelSingularSheetGlobal_translate (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (z : Lattice) (V : phaseH D) :
    abelSingularSheetGlobal D r hr0 hr1 hr (translateLp D 2 z V) =
      translateLp D 2 z (abelSingularSheetGlobal D r hr0 hr1 hr V) := by
  have hleft := tendsto_abelSingularSheetGlobal_apply D r hr0 hr1 hr (translateLp D 2 z V)
  have hright₀ := (translateLp D 2 z).continuous.tendsto
    (abelSingularSheetGlobal D r hr0 hr1 hr V)
  have hright₀ := hright₀.comp (tendsto_abelSingularSheetGlobal_apply D r hr0 hr1 hr V)
  have hcomm (n : ℕ) :
      convolutionOperator D 2 (abelSheetLatticeKernel (r n)) (translateLp D 2 z V) =
        translateLp D 2 z (convolutionOperator D 2 (abelSheetLatticeKernel (r n)) V) :=
    congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_abelSheetLatticeKernel (r n) (hr0 n) (hr1 n)))
  have hright : Tendsto (fun n =>
      convolutionOperator D 2 (abelSheetLatticeKernel (r n)) (translateLp D 2 z V))
      atTop (𝓝 (translateLp D 2 z (abelSingularSheetGlobal D r hr0 hr1 hr V))) := by
    apply hright₀.congr'
    filter_upwards with n
    exact (hcomm n).symm
  exact tendsto_nhds_unique hleft hright

/-- The native raw-reflected phase dictionary coincides with the physical
square-lattice convolution used in the spectral construction. -/
theorem phaseSeries_abelSheetKernel (D : StationaryModel) (r : ℝ)
    (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    RowTransferenceL2.phaseSeries D (abelSheetKernel r) =
      convolutionOperator D 2 (abelSheetLatticeKernel r) := by
  exact RowTransferenceL2.phaseSeries_eq_actual D (abelSheetKernel r)
    (abelSheetLatticeKernel r) (fun _ => rfl)

/-- The same global strong limit on the literal native phase-series client. -/
theorem tendsto_abelSingularSheetGlobal_phaseSeries (D : StationaryModel)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n < 1)
    (hr : Tendsto r atTop (𝓝 1)) (V : phaseH D) :
    Tendsto (fun n => RowTransferenceL2.phaseSeries D (abelSheetKernel (r n)) V)
      atTop (𝓝 (abelSingularSheetGlobal D r hr0 hr1 hr V)) := by
  apply (tendsto_abelSingularSheetGlobal_apply D r hr0 hr1 hr V).congr'
  filter_upwards with n
  exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
    (phaseSeries_abelSheetKernel D (r n) (hr0 n) (hr1 n)).symm

end

end SquareIce.MassiveMultiplier.AbelSingularSheet
