import SquareIce.InfiniteVolume.MassiveB1A2UntruncatedL2
import SquareIce.Analysis.Multipliers.B1A1RawL2
import SquareIce.Analysis.Multipliers.B2A2RawL2
import SquareIce.Analysis.Multipliers.StreamGradientB1A2VectorLp

/-!
# Untruncated phase-action `L²` correctors for the B1A1/B2A2 rows

The raw strong `(2,2)` constants for B1A1 and B2A2 are both one.  This file
transfers those estimates to the genuine stationary phase action.  Finite
cutoffs use square-window transference at the constant `C + complementary
ℓ¹-tail`; the translated-vector cutoffs converge in operator norm and the
tails tend to zero.  The final bounds therefore concern the actual
untruncated `convolutionOperator`, not just finite sums.

The four literal rows retain their signs, `faceScale`, reflection and
translation.  At `L²` each requested corrector entry is bounded by
`faceScale * ‖v‖`, uniformly in the positive mass.  No off-`L²` statement or
full `eq:mul1` conclusion is made.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2

open SquareIce InfiniteVolume MassiveMultiplier
open Transverse DiscreteMikhlin
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

set_option maxHeartbeats 800000

/-- The raw-index phase series for an arbitrary raw kernel.  Spatial
reflection is needed because finite action convolution uses negative raw
translations, whereas the actual lattice operator uses positive ones. -/
noncomputable def phaseSeries (D : StationaryModel) (K : TwoIndex → ℂ) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z : TwoIndex, rawReflect K z • reflectedPhaseTranslate D z

/-- Finite sharp cutoffs of `phaseSeries`. -/
noncomputable def phaseCutoff (D : StationaryModel) (K : TwoIndex → ℂ)
    (s : Finset TwoIndex) : Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑ z ∈ s, rawReflect K z • reflectedPhaseTranslate D z

/-- The complementary translated-vector series. -/
noncomputable def phaseComplement (D : StationaryModel) (K : TwoIndex → ℂ)
    (s : Finset TwoIndex) : Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z : {z // z ∉ s}, rawReflect K z • reflectedPhaseTranslate D z

/-- Complementary `ℓ¹` weight after the literal raw reflection. -/
noncomputable def phaseTail (K : TwoIndex → ℂ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖rawReflect K z‖

lemma phaseTail_nonneg (K : TwoIndex → ℂ) (s : Finset TwoIndex) :
    0 ≤ phaseTail K s :=
  tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_phaseTail (K : TwoIndex → ℂ) :
    Tendsto (phaseTail K) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖rawReflect K z‖)

lemma summable_phase_terms (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) :
    Summable (fun z => rawReflect K z • reflectedPhaseTranslate D z) := by
  apply Summable.of_norm_bounded (summable_rawReflect hK).norm
  intro z
  calc
    ‖rawReflect K z • reflectedPhaseTranslate D z‖ =
        ‖rawReflect K z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

lemma summable_phase_complement_terms (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} => rawReflect K z • reflectedPhaseTranslate D z) := by
  have hnorm : Summable (fun z : {z // z ∉ s} => ‖rawReflect K z‖) :=
    (summable_rawReflect hK).norm.subtype _
  apply Summable.of_norm_bounded hnorm
  intro z
  calc
    ‖rawReflect K z • reflectedPhaseTranslate D z‖ =
        ‖rawReflect K z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

lemma phaseCutoff_add_complement (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) (s : Finset TwoIndex) :
    phaseCutoff D K s + phaseComplement D K s = phaseSeries D K := by
  exact (summable_phase_terms D hK).sum_add_tsum_subtype_compl s

/-- Operator-series approximation error is exactly controlled by the raw
reflected complementary `ℓ¹` tail. -/
theorem norm_phaseSeries_sub_cutoff_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) (s : Finset TwoIndex) :
    ‖phaseSeries D K - phaseCutoff D K s‖ ≤ phaseTail K s := by
  have heq : phaseSeries D K - phaseCutoff D K s = phaseComplement D K s := by
    rw [← phaseCutoff_add_complement D hK s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded ((summable_rawReflect hK).norm.subtype _).hasSum
  intro z
  calc
    ‖rawReflect K z • reflectedPhaseTranslate D z‖ =
        ‖rawReflect K z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

/-- Sharp finite cutoffs converge in operator norm to the untruncated phase
series. -/
theorem tendsto_phaseCutoff (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) :
    Tendsto (phaseCutoff D K) atTop (𝓝 (phaseSeries D K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using norm_phaseSeries_sub_cutoff_le D hK s)
  exact tendsto_phaseTail K

/-- Reindexing the generic series gives the literal actual lattice operator.
The supplied identity fixes the raw/lattice dictionary; no kernel symmetry is
assumed. -/
theorem phaseSeries_eq_actual (D : StationaryModel) (K : TwoIndex → ℂ)
    (KLat : Lattice → ℂ)
    (hrepr : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z)) :
    phaseSeries D K = convolutionOperator D 2 KLat := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold phaseSeries convolutionOperator reflectedPhaseTranslate
  rw [← q.tsum_eq (fun w : Lattice =>
    KLat w • (translateLp D 2 w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, rawReflect, twoIndexLattice, hrepr]
  rw [hneg]

/-- The finite cutoff has precisely the representative to which finite-window
Coifman--Weiss transference applies. -/
theorem coeFn_phaseCutoff (D : StationaryModel) (K : TwoIndex → ℂ)
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    (phaseCutoff D K s v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s (rawReflect K)) s v := by
  have happly : phaseCutoff D K s v =
      ∑ z ∈ s, rawReflect K z • translateLp D 2 (-twoIndexLattice z) v := by
    simp [phaseCutoff, reflectedPhaseTranslate]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D 2 (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D 2 (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D,
        (rawReflect K z • translateLp D 2 (-twoIndexLattice z) v) x =
          rawReflect K z * (translateLp D 2 (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (rawReflect K z)
      (translateLp D 2 (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => rawReflect K z • translateLp D 2 (-twoIndexLattice z) v),
    ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  rw [hmul z, htrans z]
  simp only [cutoffCoefficient, hz, if_pos]
  rfl

/-- Finite phase cutoffs inherit the raw strong constant plus the explicit
reflected complementary `ℓ¹` tail. -/
theorem eLpNorm_phaseCutoff_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {c : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (c : ℝ≥0∞))
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    eLpNorm (phaseCutoff D K s v : Ω → ℂ) 2 (law D) ≤
      ((c : ℝ≥0∞) + ENNReal.ofReal (phaseTail K s)) *
        eLpNorm (v : Ω → ℂ) 2 (law D) := by
  have hcut : HasStrongType (discreteConvolution
      (cutoffCoefficient s (rawReflect K))) 2 2
      Measure.count Measure.count
      ((c : ℝ≥0∞) + ENNReal.ofReal (phaseTail K s)) := by
    exact hasStrongType_cutoffCoefficient_add_tail 2
      (summable_rawReflect hK)
      (hasStrongType_kernelConvolution_rawReflect 2 hraw) s
  have hstrong := hasStrongType_finiteActionConvolution_twoIndex
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    (by finiteness) s hcut (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_phaseCutoff D K s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm form of the cutoff estimate. -/
theorem norm_phaseCutoff_apply_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {c : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (c : ℝ≥0∞))
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    ‖phaseCutoff D K s v‖ ≤ ((c : ℝ) + phaseTail K s) * ‖v‖ := by
  have hbound := eLpNorm_phaseCutoff_le D hK hraw s v
  have htop : (((c : ℝ≥0∞) + ENNReal.ofReal (phaseTail K s)) *
      eLpNorm (v : Ω → ℂ) 2 (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (phaseTail_nonneg K s)] at hreal
  norm_num at hreal
  simpa only [Lp.norm_def] using hreal

theorem norm_phaseCutoff_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {c : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (c : ℝ≥0∞)) (s : Finset TwoIndex) :
    ‖phaseCutoff D K s‖ ≤ (c : ℝ) + phaseTail K s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg c.coe_nonneg (phaseTail_nonneg K s))
  exact norm_phaseCutoff_apply_le D hK hraw s

/-- The exact raw strong-`L²` constant survives the vanishing-tail limit. -/
theorem norm_phaseSeries_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {c : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (c : ℝ≥0∞)) :
    ‖phaseSeries D K‖ ≤ (c : ℝ) := by
  have hright : Tendsto (fun s : Finset TwoIndex => (c : ℝ) + phaseTail K s)
      atTop (𝓝 ((c : ℝ) + (0 : ℝ))) := (tendsto_phaseTail K).const_add (c : ℝ)
  have h := le_of_tendsto_of_tendsto' (tendsto_phaseCutoff D hK).norm
    hright (fun s => norm_phaseCutoff_le D hK hraw s)
  simpa using h

/-- Generic untruncated phase-action `L²` transference for a raw convolution,
with the raw/lattice reindexing made explicit in the conclusion. -/
theorem norm_convolutionOperator_two_le_of_raw (D : StationaryModel)
    {K : TwoIndex → ℂ} (hK : Summable K) {c : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (c : ℝ≥0∞))
    (KLat : Lattice → ℂ)
    (hrepr : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z)) :
    ‖convolutionOperator D 2 KLat‖ ≤ (c : ℝ) := by
  rw [← phaseSeries_eq_actual D K KLat hrepr]
  exact norm_phaseSeries_le D hK hraw

/-- A scalar multiple of a translated reflected kernel, on raw indices. -/
def scaledReflectedRawKernel (C : ℂ) (a : TwoIndex) (K : TwoIndex → ℂ) :
    TwoIndex → ℂ := fun k => C * K (-(k - a))

/-- The raw scaled/translated/reflected dictionary preserves a strong estimate
with constant `‖C‖ₑ * c`. -/
theorem hasStrongType_two_scaledReflectedRawKernel {K : TwoIndex → ℂ}
    {c : ℝ≥0∞}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count c) (C : ℂ) (a : TwoIndex) :
    HasStrongType (kernelConvolution (scaledReflectedRawKernel C a K)) 2 2
      Measure.count Measure.count (‖C‖ₑ * c) := by
  have h := hasStrongType_scaledReflectedConvolution hraw C a
  have heq : kernelConvolution (scaledReflectedRawKernel C a K) =
      scaledReflectedConvolution C a K := by
    funext f n
    exact kernelConvolution_const_mul C (fun k => K (-(k - a))) f n
  rw [heq]
  exact h

/-- The missing raw/reflected dictionary for B2A2, dual to the B1A1 theorem in
`B1A1RawL2`. -/
theorem reflectedB2A2_eq_periodicB2A2Kernel_reindexed {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) :
    reflectedB2A2 μ z = periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm (-z)) := by
  change periodicKernel2 (periodicB2A2Coefficient μ)
    ((finTwoArrowEquiv ℤ).symm (-z)) = _
  exact (periodicB2A2Kernel_eq_periodicKernel2 hμ _).symm

/-- North displacement on the raw `TwoIndex` presentation. -/
def rawStepOneB2A2 : TwoIndex := ![0, 1]

lemma neg_sub_stepOneB2A2_reindex (n : TwoIndex) :
    -(finTwoArrowEquiv ℤ n - step 1) =
      finTwoArrowEquiv ℤ (-(n - rawStepOneB2A2)) := by
  apply Prod.ext <;>
    simp [step, rawStepOneB2A2, finTwoArrowEquiv, piFinTwoEquiv,
      Matrix.vecHead, Matrix.vecTail]

/-- Literal B1A1 row zero of `D u₁`: negative `faceScale` and east translate. -/
lemma streamGradientKernelOne_zero_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelOne μ 0 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        massiveB1A1Kernel μ (-(n - rawStepZero)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0) (reflectedB1A1 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB1A1_eq_massiveB1A1Kernel_reindexed hμ,
    neg_sub_stepZero_reindex, Equiv.symm_apply_apply]

/-- Literal B1A1 row two of `D u₁`: positive `faceScale` and `(1,1)` translate. -/
lemma streamGradientKernelOne_two_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelOne μ 2 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        massiveB1A1Kernel μ (-(n - rawStepZeroOne)) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB1A1 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB1A1_eq_massiveB1A1Kernel_reindexed hμ,
    neg_sub_stepZeroOne_reindex, Equiv.symm_apply_apply]

/-- Literal B2A2 row one of `D u₂`: negative `faceScale` and `(1,1)` translate. -/
lemma streamGradientKernelTwo_one_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelTwo μ 1 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel μ (-(n - rawStepZeroOne)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB2A2 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_eq_periodicB2A2Kernel_reindexed hμ,
    neg_sub_stepZeroOne_reindex, Equiv.symm_apply_apply]

/-- Literal B2A2 row three of `D u₂`: positive `faceScale` and north translate. -/
lemma streamGradientKernelTwo_three_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelTwo μ 3 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel μ (-(n - rawStepOneB2A2)) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 1) (reflectedB2A2 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_eq_periodicB2A2Kernel_reindexed hμ,
    neg_sub_stepOneB2A2_reindex, Equiv.symm_apply_apply]

/-- Reindexing a summable lattice row to `TwoIndex` preserves summability. -/
lemma summable_raw_row {KLat : Lattice → ℂ} (hK : Summable KLat) :
    Summable (fun n : TwoIndex => KLat (finTwoArrowEquiv ℤ n)) := by
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr hK

/-- B1A1 row zero, raw strong `L²` estimate after all literal changes of
variables. -/
theorem hasStrongType_two_raw_streamGradientKernelOne_zero {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelOne μ 0 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    (hasStrongType_two_kernelConvolution_massiveB1A1 hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
  have heq : (fun n : TwoIndex => streamGradientKernelOne μ 0 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
        (massiveB1A1Kernel μ) := by
    funext n
    exact streamGradientKernelOne_zero_reindex hμ n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- B1A1 row two, with the positive sign and diagonal displacement. -/
theorem hasStrongType_two_raw_streamGradientKernelOne_two {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelOne μ 2 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    (hasStrongType_two_kernelConvolution_massiveB1A1 hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
  have heq : (fun n : TwoIndex => streamGradientKernelOne μ 2 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
        (massiveB1A1Kernel μ) := by
    funext n
    exact streamGradientKernelOne_two_reindex hμ n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- B2A2 row one, with the negative sign and diagonal displacement. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_one {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo μ 1 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
  have heq : (fun n : TwoIndex => streamGradientKernelTwo μ 1 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
        (periodicB2A2Kernel μ) := by
    funext n
    exact streamGradientKernelTwo_one_reindex hμ n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- B2A2 row three, with the positive sign and north displacement. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_three {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo μ 3 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepOneB2A2
  have heq : (fun n : TwoIndex => streamGradientKernelTwo μ 3 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (SquareIce.Stream.faceScale : ℂ) rawStepOneB2A2
        (periodicB2A2Kernel μ) := by
    funext n
    exact streamGradientKernelTwo_three_reindex hμ n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- Actual untruncated operator bound for B1A1 row zero. -/
theorem norm_convolutionOperator_streamGradientKernelOne_zero
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelOne μ 0)‖ ≤
      SquareIce.Stream.faceScale := by
  have h := norm_convolutionOperator_two_le_of_raw D
    (summable_raw_row (summable_streamGradientKernelOne hμ 0))
    (hasStrongType_two_raw_streamGradientKernelOne_zero hμ)
    (streamGradientKernelOne μ 0) (fun z => by simp)
  simpa only [coe_nnnorm, norm_neg, complex_norm_faceScale] using h

/-- Actual untruncated operator bound for B1A1 row two. -/
theorem norm_convolutionOperator_streamGradientKernelOne_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelOne μ 2)‖ ≤
      SquareIce.Stream.faceScale := by
  have h := norm_convolutionOperator_two_le_of_raw D
    (summable_raw_row (summable_streamGradientKernelOne hμ 2))
    (hasStrongType_two_raw_streamGradientKernelOne_two hμ)
    (streamGradientKernelOne μ 2) (fun z => by simp)
  simpa only [coe_nnnorm, complex_norm_faceScale] using h

/-- Actual untruncated operator bound for B2A2 row one. -/
theorem norm_convolutionOperator_streamGradientKernelTwo_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 1)‖ ≤
      SquareIce.Stream.faceScale := by
  have h := norm_convolutionOperator_two_le_of_raw D
    (summable_raw_row (summable_streamGradientKernelTwo hμ 1))
    (hasStrongType_two_raw_streamGradientKernelTwo_one hμ)
    (streamGradientKernelTwo μ 1) (fun z => by simp)
  simpa only [coe_nnnorm, norm_neg, complex_norm_faceScale] using h

/-- Actual untruncated operator bound for B2A2 row three. -/
theorem norm_convolutionOperator_streamGradientKernelTwo_three
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 3)‖ ≤
      SquareIce.Stream.faceScale := by
  have h := norm_convolutionOperator_two_le_of_raw D
    (summable_raw_row (summable_streamGradientKernelTwo hμ 3))
    (hasStrongType_two_raw_streamGradientKernelTwo_three hμ)
    (streamGradientKernelTwo μ 3) (fun z => by simp)
  simpa only [coe_nnnorm, complex_norm_faceScale] using h

/-- Genuine B1A1 east-face corrector estimate on the supplied stationary
model.  This is the actual `phaseComponentLp`, not a raw row seminorm. -/
theorem norm_phaseComponentLp_streamCorrectorOne_zero
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 0 (streamCorrectorOne D 2 μ v)‖ ≤
      SquareIce.Stream.faceScale * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D 2 hμ]
  exact (convolutionOperator D 2 (streamGradientKernelOne μ 0)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientKernelOne_zero D hμ) v

/-- Genuine B1A1 southwest-face corrector estimate. -/
theorem norm_phaseComponentLp_streamCorrectorOne_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 2 (streamCorrectorOne D 2 μ v)‖ ≤
      SquareIce.Stream.faceScale * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D 2 hμ]
  exact (convolutionOperator D 2 (streamGradientKernelOne μ 2)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientKernelOne_two D hμ) v

/-- Genuine B2A2 southwest-face corrector estimate. -/
theorem norm_phaseComponentLp_streamCorrectorTwo_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 1 (streamCorrectorTwo D 2 μ v)‖ ≤
      SquareIce.Stream.faceScale * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D 2 hμ]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 1)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientKernelTwo_one D hμ) v

/-- Genuine B2A2 north-face corrector estimate. -/
theorem norm_phaseComponentLp_streamCorrectorTwo_three
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 3 (streamCorrectorTwo D 2 μ v)‖ ≤
      SquareIce.Stream.faceScale * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D 2 hμ]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 3)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientKernelTwo_three D hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
