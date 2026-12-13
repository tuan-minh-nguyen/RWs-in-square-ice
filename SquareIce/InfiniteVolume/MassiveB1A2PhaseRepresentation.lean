import SquareIce.Analysis.Multipliers.FirstFamilyFullRangeLp
import SquareIce.InfiniteVolume.MassiveSourceFaceL2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Pointwise raw-orbit representation of the massive `b₁A₂` phase convolution

This module supplies the exact random-variable layer between raw convolution
on `TwoIndex` and convolution for the canonical checkerboard-phase action.
The orbit is sampled by negative lattice translations.  With this convention,
raw output at `n` is phase convolution evaluated at `τ_(-n) x`; in particular,
at `n = 0` the two series use exactly the same coefficient and translate.

The convergence proof uses only the already proved summability of the massive
`μ > 0` kernel and `Lp.coeFn_tsum`.  This is not Coifman--Weiss transference:
no mass-uniform strong-`Lp` estimate for the phase action is inferred here.
The reversed-conjugate Hilbert-adjoint kernel is treated separately from the
plain spatial reflection occurring in the literal stream-gradient entries.
-/

open scoped BigOperators ENNReal ComplexConjugate Topology
open MeasureTheory Filter
open SquareIce.MassiveHeat

namespace SquareIce.InfiniteVolume.PhaseAugmented

open SquareIce.InfiniteVolume
open SquareIce.MassiveMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

/-- The raw lattice orbit sampled by negative phase-action translations. -/
def phaseOrbit (v : Ω → ℂ) (x : Ω) (m : TwoIndex) : ℂ :=
  v (augTranslate (-(finTwoArrowEquiv ℤ m)) x)

/-- Pointwise evaluation of an absolutely convergent operator series on its
actual augmented random variables. -/
theorem coeFn_convolutionOperator (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {K : Lattice → ℂ} (hK : Summable K)
    (v : Lp ℂ p (law D)) :
    (convolutionOperator D p K v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z, K z * v (augTranslate z x) := by
  rw [convolutionOperator_apply D p hK]
  have hnorm : Summable (fun z => ‖K z • translateLp D p z v‖) := by
    apply Summable.of_norm_bounded (hK.norm.mul_right ‖v‖)
    intro z
    simp [norm_smul]
  have he : (∑' z, ‖K z • translateLp D p z v‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have htranslate : ∀ z : Lattice,
      ∀ᵐ x ∂law D, (translateLp D p z v) x = v (augTranslate z x) := fun z =>
    coeFn_translateLp D p z v
  have hsmul : ∀ z : Lattice,
      ∀ᵐ x ∂law D, (K z • translateLp D p z v) x =
        K z * (translateLp D p z v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (K z) (translateLp D p z v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_tsum he, ae_all_iff.mpr htranslate,
    ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  apply tsum_congr
  intro z
  rw [hmul z, htrans z]

/-- Exact raw-orbit reindexing.  The substitution `m = n - e.symm z`
preserves the raw coefficient `K (n - m)`; no coefficient reversal occurs. -/
theorem kernelConvolution_phaseOrbit
    (K : TwoIndex → ℂ) (KLat : Lattice → ℂ)
    (hK : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z))
    (v : Ω → ℂ) (x : Ω) (n : TwoIndex) :
    kernelConvolution K (phaseOrbit v x) n =
      ∑' z : Lattice, KLat z *
        v (augTranslate z (augTranslate (-(finTwoArrowEquiv ℤ n)) x)) := by
  let q : Lattice ≃ TwoIndex :=
    (finTwoArrowEquiv ℤ).symm.trans (Equiv.subLeft n)
  unfold kernelConvolution
  rw [← q.tsum_eq]
  apply tsum_congr
  intro z
  have hindex : -(finTwoArrowEquiv ℤ (n - (finTwoArrowEquiv ℤ).symm z)) =
      z + -(finTwoArrowEquiv ℤ n) := by
    apply Prod.ext
    · change -(n 0 - z.1) = z.1 + -(n 0)
      abel
    · change -(n 1 - z.2) = z.2 + -(n 1)
      abel
  change K (n - (n - (finTwoArrowEquiv ℤ).symm z)) *
      v (augTranslate (-(finTwoArrowEquiv ℤ
        (n - (finTwoArrowEquiv ℤ).symm z))) x) = _
  have hraw : n - (n - (finTwoArrowEquiv ℤ).symm z) =
      (finTwoArrowEquiv ℤ).symm z := by abel
  rw [hraw, ← hK z, ← augTranslate_add, hindex]

/-- Simultaneously at every raw output index, the raw orbit convolution is the
phase-action convolution evaluated at the corresponding negative translate. -/
theorem kernelConvolution_phaseOrbit_eq_coeFn
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : TwoIndex → ℂ) (KLat : Lattice → ℂ)
    (hK : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z))
    (hKs : Summable KLat) (v : Lp ℂ p (law D)) :
    ∀ᵐ x ∂law D, ∀ n : TwoIndex,
      kernelConvolution K (phaseOrbit v x) n =
        (convolutionOperator D p KLat v)
          (augTranslate (-(finTwoArrowEquiv ℤ n)) x) := by
  have hpoint := coeFn_convolutionOperator D p hKs v
  have htrans (n : TwoIndex) : ∀ᵐ x ∂law D,
      (convolutionOperator D p KLat v)
          (augTranslate (-(finTwoArrowEquiv ℤ n)) x) =
        ∑' z, KLat z * v (augTranslate z
          (augTranslate (-(finTwoArrowEquiv ℤ n)) x)) :=
    ae_comp (measurePreserving_augTranslate D (-(finTwoArrowEquiv ℤ n))) hpoint
  filter_upwards [ae_all_iff.mpr htrans] with x hx
  intro n
  rw [kernelConvolution_phaseOrbit K KLat hK]
  exact (hx n).symm

/-- The literal massive `b₁A₂` raw orbit identifies with its phase-action
convolution, for every `1 ≤ p` and every supplied stationary model. -/
theorem kernelConvolution_massiveB1A2_phaseOrbit_eq_coeFn
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    ∀ᵐ x ∂law D, ∀ n : TwoIndex,
      kernelConvolution (massiveB1A2Kernel μ) (phaseOrbit v x) n =
        (convolutionOperator D p (massiveB1A2LatticeKernel μ) v)
          (augTranslate (-(finTwoArrowEquiv ℤ n)) x) :=
  kernelConvolution_phaseOrbit_eq_coeFn D p
    (massiveB1A2Kernel μ) (massiveB1A2LatticeKernel μ)
    (fun _ => rfl) (summable_massiveB1A2LatticeKernel hμ) v

/-- The zero-index raw orbit is literally the phase-action convolution at the
same random variable.  This is the equator case used by orbitwise estimates. -/
theorem kernelConvolution_massiveB1A2_phaseOrbit_zero_eq_coeFn
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    ∀ᵐ x ∂law D,
      kernelConvolution (massiveB1A2Kernel μ) (phaseOrbit v x) 0 =
        convolutionOperator D p (massiveB1A2LatticeKernel μ) v x := by
  filter_upwards [kernelConvolution_massiveB1A2_phaseOrbit_eq_coeFn D p hμ v]
    with x hx
  have h := hx 0
  change kernelConvolution (massiveB1A2Kernel μ) (phaseOrbit v x) 0 =
    convolutionOperator D p (massiveB1A2LatticeKernel μ) v
      (augTranslate (0 : Lattice) x) at h
  rwa [augTranslate_zero] at h

/-- The lattice form of the actual Hilbert-adjoint kernel: reverse the spatial
index and conjugate, in exactly this order. -/
def massiveAdjointB1A2LatticeKernel (μ : ℝ) : Lattice → ℂ := fun z =>
  conj (massiveB1A2LatticeKernel μ (-z))

lemma massiveAdjointB1A2LatticeKernel_eq_raw (μ : ℝ) (z : Lattice) :
    massiveAdjointB1A2LatticeKernel μ z =
      massiveAdjointB1A2Kernel μ ((finTwoArrowEquiv ℤ).symm z) := by
  unfold massiveAdjointB1A2LatticeKernel massiveAdjointB1A2Kernel
    massiveB1A2LatticeKernel
  congr 2

lemma summable_massiveAdjointB1A2LatticeKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveAdjointB1A2LatticeKernel μ) := by
  have hr : Summable (reflectCoefficient (massiveB1A2LatticeKernel μ)) :=
    summable_reflectCoefficient (summable_massiveB1A2LatticeKernel hμ)
  have hc := Complex.summable_conj.mpr hr
  exact hc.congr (fun _ => rfl)

/-- Raw-orbit representation of the reversed-conjugate adjoint.  Conjugation
is present in both the raw kernel and its phase-action lattice form. -/
theorem kernelConvolution_massiveAdjointB1A2_phaseOrbit_eq_coeFn
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    ∀ᵐ x ∂law D, ∀ n : TwoIndex,
      kernelConvolution (massiveAdjointB1A2Kernel μ) (phaseOrbit v x) n =
        (convolutionOperator D p (massiveAdjointB1A2LatticeKernel μ) v)
          (augTranslate (-(finTwoArrowEquiv ℤ n)) x) :=
  kernelConvolution_phaseOrbit_eq_coeFn D p
    (massiveAdjointB1A2Kernel μ) (massiveAdjointB1A2LatticeKernel μ)
    (massiveAdjointB1A2LatticeKernel_eq_raw μ)
    (summable_massiveAdjointB1A2LatticeKernel hμ) v

end
end SquareIce.InfiniteVolume.PhaseAugmented

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveMultiplier

noncomputable section

/-- Pointwise random-variable form of every component of the second genuine
stream corrector.  The coefficient is the literal reflected kernel. -/
theorem coeFn_phaseComponentLp_streamCorrectorTwo
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (k : Fin 4) (v : Lp ℂ p (law D)) :
    (phaseComponentLp D p k (streamCorrectorTwo D p μ v) : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z, streamGradientKernelTwo μ k z * v (augTranslate z x) := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  exact coeFn_convolutionOperator D p (summable_streamGradientKernelTwo hμ k) v

lemma streamGradientKernelTwo_zero_eq {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelTwo μ 0 z =
      -(SquareIce.Stream.faceScale : ℂ) *
        massiveB1A2LatticeKernel μ (-(z - step 0)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0) (reflectedB1A2 μ) z = _
  rw [reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel hμ]
  rfl

lemma streamGradientKernelTwo_two_eq {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelTwo μ 2 z =
      (SquareIce.Stream.faceScale : ℂ) *
        massiveB1A2LatticeKernel μ (-(z - (step 0 + step 1))) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    translatedCoefficient (step 0 + step 1) (reflectedB1A2 μ) z = _
  rw [reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel hμ]
  rfl

/-- The east face of `D u₂`, evaluated on the actual phase observable.  The
coefficient is a plain spatial reflection of the raw kernel, not its conjugate
Hilbert adjoint. -/
theorem coeFn_phaseComponentLp_streamCorrectorTwo_zero
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    (phaseComponentLp D p 0 (streamCorrectorTwo D p μ v) : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z,
        (-(SquareIce.Stream.faceScale : ℂ) *
          massiveB1A2LatticeKernel μ (-(z - step 0))) * v (augTranslate z x) := by
  filter_upwards [coeFn_phaseComponentLp_streamCorrectorTwo D p hμ 0 v]
    with x hx
  rw [hx]
  apply tsum_congr
  intro z
  rw [← streamGradientKernelTwo_zero_eq hμ]

/-- The southwest face has the additional diagonal translate and positive
sign of the literal `streamGradientKernelTwo` definition. -/
theorem coeFn_phaseComponentLp_streamCorrectorTwo_two
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    (phaseComponentLp D p 2 (streamCorrectorTwo D p μ v) : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z,
        ((SquareIce.Stream.faceScale : ℂ) *
          massiveB1A2LatticeKernel μ (-(z - (step 0 + step 1)))) *
            v (augTranslate z x) := by
  filter_upwards [coeFn_phaseComponentLp_streamCorrectorTwo D p hμ 2 v]
    with x hx
  rw [hx]
  apply tsum_congr
  intro z
  rw [← streamGradientKernelTwo_two_eq hμ]

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
