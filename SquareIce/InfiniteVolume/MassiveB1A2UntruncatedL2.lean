import SquareIce.Analysis.Multipliers.RawConvolutionYoung
import SquareIce.InfiniteVolume.PhaseTwoIndexTransference
import SquareIce.InfiniteVolume.MassiveB1A2PhaseRepresentation

/-!
# Untruncated mass-uniform `L²` transference for massive `b₁A₂`

The full raw `L²` constant is two. For a finite support cutoff, transference
is applied at constant `2 + complementary-l1-tail`. The same translated-vector
series gives both the genuine phase cutoff and convergence to the genuine
phase `convolutionOperator`. The tails tend to zero along `Finset.atTop`, so
the final phase operator norm is at most two, independently of the mass.

The raw kernel is spatially reflected in order to match the negative raw
displacements in `finiteActionConvolution` with the positive translations in
`convolutionOperator`. This is reflection, not conjugate adjointness and not
an assumed symmetry of the kernel.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

/-- Plain spatial reflection of a raw sequence. -/
def rawReflect (f : TwoIndex → ℂ) : TwoIndex → ℂ := fun n => f (-n)

lemma measurePreserving_rawReflect :
    MeasurePreserving (fun n : TwoIndex => -n) Measure.count Measure.count :=
  measurePreserving_count_of_bijective' (Equiv.neg TwoIndex).bijective

lemma memLp_rawReflect {f : TwoIndex → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p Measure.count) : MemLp (rawReflect f) p Measure.count :=
  hf.comp_measurePreserving measurePreserving_rawReflect

lemma eLpNorm_rawReflect (f : TwoIndex → ℂ) (p : ℝ≥0∞) :
    eLpNorm (rawReflect f) p Measure.count = eLpNorm f p Measure.count :=
  eLpNorm_comp_measurePreserving (measurable_of_countable _).aestronglyMeasurable
    measurePreserving_rawReflect

lemma kernelConvolution_rawReflect (K f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (rawReflect K) f n =
      kernelConvolution K (rawReflect f) (-n) := by
  unfold kernelConvolution rawReflect
  simpa only [Equiv.neg_apply, neg_neg, neg_add, sub_eq_add_neg] using
    ((Equiv.neg TwoIndex).tsum_eq (fun m => K (-(n - m)) * f m)).symm

/-- Reflection preserves every raw strong bound with exactly the same
constant. -/
theorem hasStrongType_kernelConvolution_rawReflect
    (p : ℝ≥0∞) {K : TwoIndex → ℂ} {C : ℝ≥0∞}
    (hraw : HasStrongType (kernelConvolution K) p p Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (rawReflect K)) p p
      Measure.count Measure.count C := by
  intro f hf
  have hout := hraw (rawReflect f) (memLp_rawReflect hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hfun : kernelConvolution (rawReflect K) f =
      (kernelConvolution K (rawReflect f)) ∘ (fun n : TwoIndex => -n) := by
    funext n
    exact kernelConvolution_rawReflect K f n
  rw [hfun, eLpNorm_comp_measurePreserving
    (measurable_of_countable _).aestronglyMeasurable measurePreserving_rawReflect]
  exact hout.2.trans_eq (congrArg (C * ·) (eLpNorm_rawReflect f p))

lemma summable_rawReflect {K : TwoIndex → ℂ} (hK : Summable K) :
    Summable (rawReflect K) :=
  (Equiv.neg TwoIndex).summable_iff.mpr hK

/-- The literal massive `b₁A₂` kernel after plain spatial reflection. -/
def reflectedMassiveB1A2Kernel (μ : ℝ) : TwoIndex → ℂ :=
  rawReflect (massiveB1A2Kernel μ)

lemma summable_reflectedMassiveB1A2Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectedMassiveB1A2Kernel μ) :=
  summable_rawReflect (summable_massiveB1A2Kernel hμ)

lemma hasStrongType_two_reflectedMassiveB1A2Kernel {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (reflectedMassiveB1A2Kernel μ)) 2 2
      Measure.count Measure.count ((2 : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_rawReflect 2
    (hasStrongType_two_kernelConvolution_massiveB1A2 hμ)

/-- Reflected complementary `ℓ¹` tail used only as an approximation error. -/
noncomputable def reflectedTail (μ : ℝ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖reflectedMassiveB1A2Kernel μ z‖

lemma reflectedTail_nonneg (μ : ℝ) (s : Finset TwoIndex) : 0 ≤ reflectedTail μ s :=
  tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_reflectedTail (μ : ℝ) :
    Tendsto (reflectedTail μ) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖reflectedMassiveB1A2Kernel μ z‖)

/-- The raw-index phase translations appearing after reindexing the genuine
lattice convolution by `z ↦ -twoIndexLattice z`. -/
noncomputable def reflectedPhaseTranslate (D : StationaryModel) (z : TwoIndex) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  (translateLp D 2 (-twoIndexLattice z)).toContinuousLinearMap

/-- The finite phase cutoffs to which finite-support transference applies. -/
noncomputable def reflectedCutoffOperator (D : StationaryModel)
    (s : Finset TwoIndex) (μ : ℝ) : Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑ z ∈ s, reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z

/-- Untruncated raw-index phase series. -/
noncomputable def reflectedSeriesOperator (D : StationaryModel) (μ : ℝ) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z : TwoIndex, reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z

/-- The complementary translated-vector series. -/
noncomputable def reflectedComplementOperator (D : StationaryModel)
    (s : Finset TwoIndex) (μ : ℝ) : Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z : {z // z ∉ s},
    reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z

lemma summable_reflectedPhase_terms (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun z => reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z) := by
  apply Summable.of_norm_bounded (summable_reflectedMassiveB1A2Kernel hμ).norm
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

lemma summable_reflectedComplement_terms (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} =>
      reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z) := by
  have hnorm : Summable (fun z : {z // z ∉ s} =>
      ‖reflectedMassiveB1A2Kernel μ z‖) :=
    (summable_reflectedMassiveB1A2Kernel hμ).norm.subtype _
  apply Summable.of_norm_bounded hnorm
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

lemma reflectedCutoff_add_complement (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (s : Finset TwoIndex) :
    reflectedCutoffOperator D s μ + reflectedComplementOperator D s μ =
      reflectedSeriesOperator D μ := by
  exact (summable_reflectedPhase_terms D hμ).sum_add_tsum_subtype_compl s

/-- The phase operator-series error is bounded by exactly the raw reflected
complementary `ℓ¹` tail. -/
theorem norm_reflectedSeries_sub_cutoff_le (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (s : Finset TwoIndex) :
    ‖reflectedSeriesOperator D μ - reflectedCutoffOperator D s μ‖ ≤ reflectedTail μ s := by
  have heq : reflectedSeriesOperator D μ - reflectedCutoffOperator D s μ =
      reflectedComplementOperator D s μ := by
    rw [← reflectedCutoff_add_complement D hμ s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded
    ((summable_reflectedMassiveB1A2Kernel hμ).norm.subtype _).hasSum
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslate D z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslate D z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

/-- Sharp support cutoffs converge in operator norm to the untruncated
translated-vector series. -/
theorem tendsto_reflectedCutoffOperator (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : Finset TwoIndex => reflectedCutoffOperator D s μ)
      atTop (𝓝 (reflectedSeriesOperator D μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun s => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using norm_reflectedSeries_sub_cutoff_le D hμ s)
  exact tendsto_reflectedTail μ

/-- The reindexed series is the actual massive `b₁A₂` phase
`convolutionOperator`, with no index reversal omitted. -/
theorem reflectedSeriesOperator_eq_actual (D : StationaryModel) (μ : ℝ) :
    reflectedSeriesOperator D μ =
      convolutionOperator D 2 (massiveB1A2LatticeKernel μ) := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold reflectedSeriesOperator convolutionOperator reflectedPhaseTranslate
  rw [← q.tsum_eq (fun w : Lattice =>
    massiveB1A2LatticeKernel μ w • (translateLp D 2 w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, reflectedMassiveB1A2Kernel, rawReflect, twoIndexLattice,
    massiveB1A2LatticeKernel]
  rw [hneg]

/-- Finite phase cutoffs have exactly the finite-action representative used
by Coifman--Weiss transference. -/
theorem coeFn_reflectedCutoffOperator (D : StationaryModel) (μ : ℝ)
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    (reflectedCutoffOperator D s μ v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s (reflectedMassiveB1A2Kernel μ)) s v := by
  have happly : reflectedCutoffOperator D s μ v =
      ∑ z ∈ s, reflectedMassiveB1A2Kernel μ z •
        translateLp D 2 (-twoIndexLattice z) v := by
    simp [reflectedCutoffOperator, reflectedPhaseTranslate]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D 2 (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D 2 (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D,
        (reflectedMassiveB1A2Kernel μ z • translateLp D 2 (-twoIndexLattice z) v) x =
          reflectedMassiveB1A2Kernel μ z *
            (translateLp D 2 (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (reflectedMassiveB1A2Kernel μ z)
      (translateLp D 2 (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => reflectedMassiveB1A2Kernel μ z • translateLp D 2 (-twoIndexLattice z) v),
    ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  rw [hmul z, htrans z]
  simp only [cutoffCoefficient, hz, if_pos]
  rfl

/-- Every reflected mass cutoff is strong `(2,2)` on the genuine phase action,
at the explicit finite constant `2 + reflectedTail`. -/
theorem eLpNorm_reflectedCutoff_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    eLpNorm (reflectedCutoffOperator D s μ v : Ω → ℂ) 2 (law D) ≤
      (((2 : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) *
        eLpNorm (v : Ω → ℂ) 2 (law D) := by
  have hraw : HasStrongType (discreteConvolution
      (cutoffCoefficient s (reflectedMassiveB1A2Kernel μ))) 2 2
      Measure.count Measure.count
      (((2 : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) :=
    hasStrongType_cutoffCoefficient_add_tail 2
      (summable_reflectedMassiveB1A2Kernel hμ)
      (hasStrongType_two_reflectedMassiveB1A2Kernel hμ) s
  have hstrong := hasStrongType_finiteActionConvolution_twoIndex
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    (by finiteness) s hraw (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_reflectedCutoffOperator D μ s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm form of the finite phase cutoff estimate. -/
theorem norm_reflectedCutoffOperator_apply_le (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    ‖reflectedCutoffOperator D s μ v‖ ≤ (2 + reflectedTail μ s) * ‖v‖ := by
  have hbound := eLpNorm_reflectedCutoff_le D hμ s v
  have htop : ((((2 : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) *
      eLpNorm (v : Ω → ℂ) 2 (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (reflectedTail_nonneg μ s)] at hreal
  norm_num at hreal
  simpa only [Lp.norm_def] using hreal

/-- Operator-norm form of the same cutoff estimate. -/
theorem norm_reflectedCutoffOperator_le (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (s : Finset TwoIndex) :
    ‖reflectedCutoffOperator D s μ‖ ≤ 2 + reflectedTail μ s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (by norm_num) (reflectedTail_nonneg μ s))
  exact norm_reflectedCutoffOperator_apply_le D hμ s

/-- **Untruncated raw-index phase closure:** the exact raw strong-`L²`
constant two survives the vanishing-tail limit. -/
theorem norm_reflectedSeriesOperator_le_two (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) : ‖reflectedSeriesOperator D μ‖ ≤ 2 := by
  have hright : Tendsto (fun s : Finset TwoIndex => 2 + reflectedTail μ s)
      atTop (𝓝 (2 + (0 : ℝ))) := (tendsto_reflectedTail μ).const_add 2
  have h := le_of_tendsto_of_tendsto' (tendsto_reflectedCutoffOperator D hμ).norm
    hright (fun s => norm_reflectedCutoffOperator_le D hμ s)
  simpa using h

/-- **Actual untruncated massive `b₁A₂` phase-action estimate.** For every
supplied stationary model and every positive mass, the literal
`convolutionOperator` has `L²` norm at most the mass-independent constant two. -/
theorem norm_convolutionOperator_massiveB1A2_two_le_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (massiveB1A2LatticeKernel μ)‖ ≤ 2 := by
  rw [← reflectedSeriesOperator_eq_actual D μ]
  exact norm_reflectedSeriesOperator_le_two D hμ

/-- Observable-level form on phase-augmented `L²`. No cylinder, measurable
representative, convergence, or additional stationarity premise is added. -/
theorem norm_convolutionOperator_massiveB1A2_two_apply_le_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖convolutionOperator D 2 (massiveB1A2LatticeKernel μ) v‖ ≤ 2 * ‖v‖ :=
  (convolutionOperator D 2 (massiveB1A2LatticeKernel μ)).le_of_opNorm_le
    (norm_convolutionOperator_massiveB1A2_two_le_two D hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
