import SquareIce.InfiniteVolume.MassiveB1A2UntruncatedLp
import SquareIce.Analysis.B2A1FullRangeLp

/-!
# Untruncated mass-uniform finite-`Lᵖ` transference for massive `b₂A₁`

The literal raw identity is `b₂A₁ = -b₁A₂` after coordinate exchange.  Sharp
finite windows are transferred directly to the canonical phase action, so no
invariance of the stationary law under coordinate exchange is assumed.  The
translated operator series converges in operator norm and its tail vanishes.
The final constant is exactly the same three-branch raw constant as B1A2.

This is a scalar channel estimate.  It is not a vector corrector statement,
`eq:mul1`, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.MassiveMultiplier

noncomputable section

open InfiniteVolume InfiniteVolume.PhaseAugmented MassiveHeat
open InfiniteVolume.PhaseAugmented.UntruncatedL2

/-- The exact three-branch raw B1A2 constant also bounds raw B2A1.  Coordinate
exchange and the outer negative sign preserve the strong norm exactly. -/
theorem hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant_nnreal
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0} (hp : 1 < p) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      (b1A2RawStrongConstant p : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ
    (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hp)

/-- The literal B2A1 coefficient sequence on the square lattice. -/
def periodicB2A1LatticeKernel (μ : ℝ) : Lattice → ℂ :=
  fun z => periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z)

/-- The new name is definitionally the same lattice object as the smooth
periodic-kernel dictionary after the proved Fourier-coefficient identity. -/
lemma periodicB2A1LatticeKernel_eq_smooth {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    periodicB2A1LatticeKernel μ z =
      smoothPeriodicKernel2Lattice (periodicB2A1 μ) z := by
  unfold periodicB2A1LatticeKernel smoothPeriodicKernel2Lattice
  exact periodicB2A1Kernel_eq_periodicKernel2 hμ _

lemma summable_periodicB2A1LatticeKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicB2A1LatticeKernel μ) := by
  change Summable (fun z : ℤ × ℤ =>
    periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z))
  exact (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (summable_periodicB2A1Kernel hμ)

/-- Coordinate exchange commutes with raw negation. -/
@[simp] lemma twoIndexSwap_neg (n : TwoIndex) :
    twoIndexSwap (-n) = -twoIndexSwap n := by
  funext i
  fin_cases i <;> rfl

/-- The raw-index kernel used in the phase cutoffs: plain spatial reflection
of literal B2A1.  It is also the negative coordinate swap of reflected B1A2. -/
def reflectedPeriodicB2A1Kernel (μ : ℝ) : TwoIndex → ℂ :=
  rawReflect (periodicB2A1Kernel μ)

lemma reflectedPeriodicB2A1Kernel_eq_neg_swap_b1A2 {μ : ℝ} (hμ : 0 < μ)
    (z : TwoIndex) :
    reflectedPeriodicB2A1Kernel μ z =
      -reflectedMassiveB1A2Kernel μ (twoIndexSwap z) := by
  unfold reflectedPeriodicB2A1Kernel reflectedMassiveB1A2Kernel rawReflect
  rw [periodicB2A1Kernel_eq_neg_swap_b1A2 hμ, twoIndexSwap_neg]

lemma summable_reflectedPeriodicB2A1Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectedPeriodicB2A1Kernel μ) :=
  summable_rawReflect (summable_periodicB2A1Kernel hμ)

/-- The phase-series reflection agrees literally with the existing
`reflectedB2A1` coefficient after the Fourier-kernel identification. -/
lemma reflectedPeriodicB2A1Kernel_eq_existing {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) :
    InfiniteVolume.PhaseAugmented.StreamResolvent.reflectedB2A1 μ z =
      reflectedPeriodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm z) := by
  rw [reflectedB2A1_eq_raw_reindexed hμ]
  rfl

end

end SquareIce.MassiveMultiplier

namespace SquareIce.InfiniteVolume.PhaseAugmented.B2A1UntruncatedLp

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedLp

noncomputable section

set_option maxHeartbeats 800000


/-- The reflected B2A1 complementary `ℓ¹` tail, used only as an approximation
error and not as the final operator-norm constant. -/
noncomputable def reflectedB2A1Tail (μ : ℝ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖reflectedPeriodicB2A1Kernel μ z‖

lemma reflectedB2A1Tail_nonneg (μ : ℝ) (s : Finset TwoIndex) :
    0 ≤ reflectedB2A1Tail μ s :=
  tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_reflectedB2A1Tail (μ : ℝ) :
    Tendsto (reflectedB2A1Tail μ) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖reflectedPeriodicB2A1Kernel μ z‖)

/-- The finite phase cutoffs to which general-`p` window transference applies. -/
noncomputable def reflectedB2A1CutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (s : Finset TwoIndex) (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑ z ∈ s, reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z

/-- The untruncated raw-index phase series at a finite exponent. -/
noncomputable def reflectedB2A1SeriesLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : TwoIndex, reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z

/-- The complementary translated-vector series. -/
noncomputable def reflectedB2A1ComplementLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (s : Finset TwoIndex) (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : {z // z ∉ s}, reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z

lemma summable_reflectedPhaseLp_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun z => reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z) := by
  apply Summable.of_norm_bounded (summable_reflectedPeriodicB2A1Kernel hμ).norm
  intro z
  calc
    ‖reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedPeriodicB2A1Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedPeriodicB2A1Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedPeriodicB2A1Kernel μ z‖ := mul_one _

lemma summable_reflectedComplementLp_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} =>
      reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z) := by
  have hnorm : Summable (fun z : {z // z ∉ s} =>
      ‖reflectedPeriodicB2A1Kernel μ z‖) :=
    (summable_reflectedPeriodicB2A1Kernel hμ).norm.subtype _
  apply Summable.of_norm_bounded hnorm
  intro z
  calc
    ‖reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedPeriodicB2A1Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedPeriodicB2A1Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedPeriodicB2A1Kernel μ z‖ := mul_one _

lemma reflectedCutoffLp_add_complement (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    reflectedB2A1CutoffLpOperator D p s μ + reflectedB2A1ComplementLpOperator D p s μ =
      reflectedB2A1SeriesLpOperator D p μ := by
  exact (summable_reflectedPhaseLp_terms D p hμ).sum_add_tsum_subtype_compl s

/-- The phase operator-series error is the reflected complementary `ℓ¹` tail. -/
theorem norm_reflectedSeriesLp_sub_cutoff_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    ‖reflectedB2A1SeriesLpOperator D p μ - reflectedB2A1CutoffLpOperator D p s μ‖ ≤
      reflectedB2A1Tail μ s := by
  have heq : reflectedB2A1SeriesLpOperator D p μ - reflectedB2A1CutoffLpOperator D p s μ =
      reflectedB2A1ComplementLpOperator D p s μ := by
    rw [← reflectedCutoffLp_add_complement D p hμ s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded
    ((summable_reflectedPeriodicB2A1Kernel hμ).norm.subtype _).hasSum
  intro z
  calc
    ‖reflectedPeriodicB2A1Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedPeriodicB2A1Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedPeriodicB2A1Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedPeriodicB2A1Kernel μ z‖ := mul_one _

/-- Sharp-support cutoffs converge to the actual untruncated series in
operator norm; this is not merely pointwise formal convergence. -/
theorem tendsto_reflectedB2A1CutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : Finset TwoIndex => reflectedB2A1CutoffLpOperator D p s μ)
      atTop (𝓝 (reflectedB2A1SeriesLpOperator D p μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun s => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using norm_reflectedSeriesLp_sub_cutoff_le D p hμ s)
  exact tendsto_reflectedB2A1Tail μ

/-- The reindexed raw series is literally the actual phase convolution.  The
reflection dictionary is `periodicB2A1Kernel μ (-z)` on `TwoIndex`, without
conjugation or an assumed kernel symmetry. -/
theorem reflectedB2A1SeriesLpOperator_eq_actual (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) :
    reflectedB2A1SeriesLpOperator D p μ =
      convolutionOperator D (p : ℝ≥0∞) (periodicB2A1LatticeKernel μ) := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold reflectedB2A1SeriesLpOperator convolutionOperator reflectedPhaseTranslateLp
  rw [← q.tsum_eq (fun w : Lattice =>
    periodicB2A1LatticeKernel μ w • (translateLp D (p : ℝ≥0∞) w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, reflectedPeriodicB2A1Kernel, rawReflect, twoIndexLattice,
    periodicB2A1LatticeKernel]
  rw [hneg]

/-- AE representative of a finite phase cutoff, in exactly the form required
by the general finite-window transference theorem. -/
theorem coeFn_reflectedB2A1CutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) (s : Finset TwoIndex)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (reflectedB2A1CutoffLpOperator D p s μ v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s (reflectedPeriodicB2A1Kernel μ)) s v := by
  have happly : reflectedB2A1CutoffLpOperator D p s μ v =
      ∑ z ∈ s, reflectedPeriodicB2A1Kernel μ z •
        translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v := by
    simp [reflectedB2A1CutoffLpOperator, reflectedPhaseTranslateLp]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D,
        (reflectedPeriodicB2A1Kernel μ z •
          translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
          reflectedPeriodicB2A1Kernel μ z *
            (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (reflectedPeriodicB2A1Kernel μ z)
      (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => reflectedPeriodicB2A1Kernel μ z •
        translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v),
    ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  rw [hmul z, htrans z]
  simp only [cutoffCoefficient, hz, if_pos]
  rfl

/-- Every reflected mass cutoff is strong `(p,p)` on the genuine phase
action, at `b1A2RawStrongConstant p + reflectedB2A1Tail`. -/
theorem eLpNorm_reflectedCutoffLp_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    eLpNorm (reflectedB2A1CutoffLpOperator D p s μ v : Ω → ℂ) (p : ℝ≥0∞) (law D) ≤
      ((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedB2A1Tail μ s)) *
        eLpNorm (v : Ω → ℂ) (p : ℝ≥0∞) (law D) := by
  have hraw0 := hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant_nnreal hμ hp
  have hraw : HasStrongType (kernelConvolution (reflectedPeriodicB2A1Kernel μ))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      (b1A2RawStrongConstant p : ℝ≥0∞) := by
    simpa only [reflectedPeriodicB2A1Kernel] using
      hasStrongType_kernelConvolution_rawReflect (p : ℝ≥0∞) hraw0
  have hcut : HasStrongType
      (kernelConvolution (cutoffCoefficient s (reflectedPeriodicB2A1Kernel μ)))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      ((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedB2A1Tail μ s)) :=
    hasStrongType_cutoffCoefficient_add_tail (p : ℝ≥0∞)
      (summable_reflectedPeriodicB2A1Kernel hμ) hraw s
  have hstrong := hasStrongType_phase_twoIndex_finite_support D
    (C := (b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedB2A1Tail μ s))
    (by finiteness) (p := p) (by exact_mod_cast (show p ≠ 0 by positivity)) s hcut (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_reflectedB2A1CutoffLpOperator D p μ s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm form of the finite phase cutoff estimate. -/
theorem norm_reflectedB2A1CutoffLpOperator_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖reflectedB2A1CutoffLpOperator D p s μ v‖ ≤
      ((b1A2RawStrongConstant p : ℝ) + reflectedB2A1Tail μ s) * ‖v‖ := by
  have hbound := eLpNorm_reflectedCutoffLp_le D p hp hμ s v
  have htop : (((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedB2A1Tail μ s)) *
      eLpNorm (v : Ω → ℂ) (p : ℝ≥0∞) (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (reflectedB2A1Tail_nonneg μ s), ENNReal.coe_toReal] at hreal
  simpa only [Lp.norm_def] using hreal

/-- Operator-norm form of the finite cutoff estimate. -/
theorem norm_reflectedB2A1CutoffLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) :
    ‖reflectedB2A1CutoffLpOperator D p s μ‖ ≤
      (b1A2RawStrongConstant p : ℝ) + reflectedB2A1Tail μ s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (by positivity) (reflectedB2A1Tail_nonneg μ s))
  exact norm_reflectedB2A1CutoffLpOperator_apply_le D p hp hμ s

/-- The exact raw strong constant survives the vanishing-tail limit. -/
theorem norm_reflectedB2A1SeriesLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖reflectedB2A1SeriesLpOperator D p μ‖ ≤ b1A2RawStrongConstant p := by
  have hright : Tendsto (fun s : Finset TwoIndex =>
      (b1A2RawStrongConstant p : ℝ) + reflectedB2A1Tail μ s) atTop
      (𝓝 ((b1A2RawStrongConstant p : ℝ) + (0 : ℝ))) :=
    (tendsto_reflectedB2A1Tail μ).const_add (b1A2RawStrongConstant p : ℝ)
  have h := le_of_tendsto_of_tendsto' (tendsto_reflectedB2A1CutoffLpOperator D p hμ).norm
    hright (fun s => norm_reflectedB2A1CutoffLpOperator_le D p hp hμ s)
  simpa using h

/-- **Actual untruncated massive `b₂A₁` phase-action estimate for every
finite `1 < p < ∞`.**  No mass-dependent `64 / μ` surrogate is used. -/
theorem norm_convolutionOperator_periodicB2A1_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (periodicB2A1LatticeKernel μ)‖ ≤
      b1A2RawStrongConstant p := by
  rw [← reflectedB2A1SeriesLpOperator_eq_actual D p μ]
  exact norm_reflectedB2A1SeriesLpOperator_le D p hp hμ

/-- Observable-level form of the untruncated finite-`p` estimate. -/
theorem norm_convolutionOperator_periodicB2A1_apply_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (periodicB2A1LatticeKernel μ) v‖ ≤
      (b1A2RawStrongConstant p : ℝ) * ‖v‖ :=
  (convolutionOperator D (p : ℝ≥0∞) (periodicB2A1LatticeKernel μ)).le_of_opNorm_le
    (norm_convolutionOperator_periodicB2A1_le_rawStrongConstant D p hp hμ) v

/-- The same mass-uniform estimate with the pre-existing literal smooth
periodic lattice kernel, rather than the convenience name above. -/
theorem norm_convolutionOperator_smoothPeriodicB2A1_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞)
      (MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ))‖ ≤
      b1A2RawStrongConstant p := by
  rw [show MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ) =
      periodicB2A1LatticeKernel μ from
    funext fun z => (periodicB2A1LatticeKernel_eq_smooth hμ z).symm]
  exact norm_convolutionOperator_periodicB2A1_le_rawStrongConstant D p hp hμ

/-- Observable-level estimate using only the original lattice-kernel name. -/
theorem norm_convolutionOperator_smoothPeriodicB2A1_apply_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖convolutionOperator D (p : ℝ≥0∞)
      (MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ)) v‖ ≤
      (b1A2RawStrongConstant p : ℝ) * ‖v‖ :=
  (convolutionOperator D (p : ℝ≥0∞)
    (MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ))).le_of_opNorm_le
      (norm_convolutionOperator_smoothPeriodicB2A1_le_rawStrongConstant D p hp hμ) v

/-- AE identification of the limiting raw-index series with the literal
pointwise lattice convolution.  Coupled with
`reflectedB2A1SeriesLpOperator_eq_actual`, this identifies the actual phase
operator, not just its finite cutoffs. -/
theorem coeFn_reflectedB2A1SeriesLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (reflectedB2A1SeriesLpOperator D p μ v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice, periodicB2A1LatticeKernel μ z * v (augTranslate z x) := by
  rw [reflectedB2A1SeriesLpOperator_eq_actual D p μ]
  exact coeFn_convolutionOperator D (p : ℝ≥0∞) (summable_periodicB2A1LatticeKernel hμ) v

/-- The same AE representative stated directly for the actual operator. -/
theorem coeFn_convolutionOperator_periodicB2A1_lp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (convolutionOperator D (p : ℝ≥0∞) (periodicB2A1LatticeKernel μ) v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice, periodicB2A1LatticeKernel μ z * v (augTranslate z x) :=
  coeFn_convolutionOperator D (p : ℝ≥0∞) (summable_periodicB2A1LatticeKernel hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.B2A1UntruncatedLp
