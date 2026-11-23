import SquareIce.Analysis.RawConvolutionYoung
import SquareIce.InfiniteVolume.GeneralPPhaseTransference
import SquareIce.InfiniteVolume.MassiveB1A2UntruncatedL2

/-!
# Untruncated mass-uniform finite-`Lᵖ` transference for massive `b₁A₂`

The full raw finite-exponent estimate is transferred to the canonical phase
action.  A finite cutoff has bound `b1A2RawStrongConstant p + l1-tail`; the
translated operator series converges in operator norm and the tail vanishes.
Plain spatial reflection is used only to match the orientation of the raw
window theorem with the positive translations in `convolutionOperator`.

This is a scalar channel estimate.  It is not a vector corrector statement,
`eq:mul1`, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- The explicit finite raw strong constant at exponent `p`.  The three
branches are precisely the proved low interpolation, middle `L²`, and high
adjoint-interpolation estimates.  Values outside `1 < p < ∞` are irrelevant
to the theorems below. -/
noncomputable def b1A2RawStrongConstant (p : ℝ≥0) : ℝ≥0 :=
  if (p : ℝ≥0∞) < 2 then
    C_realInterpolation 1 2 1 2 (p : ℝ≥0∞) b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo (p : ℝ≥0∞))
  else if (p : ℝ≥0∞) = 2 then 2
  else
    C_realInterpolation 1 2 1 2 (ENNReal.conjExponent (p : ℝ≥0∞))
      b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo (ENNReal.conjExponent (p : ℝ≥0∞)))

/-- The named raw constant is valid throughout the genuine finite range.
The exponent coercion from `ℝ≥0` to `ℝ≥0∞` is retained explicitly. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0} (hp : 1 < p) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      (b1A2RawStrongConstant p : ℝ≥0∞) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  rcases lt_trichotomy (p : ℝ≥0∞) 2 with hp2 | hp2 | hp2
  · simpa only [b1A2RawStrongConstant, if_pos hp2] using
      hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two hμ ⟨hpE, hp2⟩
  · have hp2' : p = 2 := by exact_mod_cast hp2
    subst p
    norm_num [b1A2RawStrongConstant]
    exact hasStrongType_two_kernelConvolution_massiveB1A2 hμ
  · have hnlt : ¬ (p : ℝ≥0∞) < 2 := not_lt_of_ge hp2.le
    have hne : (p : ℝ≥0∞) ≠ 2 := ne_of_gt hp2
    simpa only [b1A2RawStrongConstant, if_neg hnlt, if_neg hne] using
      hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt hμ hp2 (by simp)

end

end SquareIce.MassiveMultiplier

namespace SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedLp

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

noncomputable section

set_option maxHeartbeats 800000

/-- A phase translation at a finite NNReal exponent, after the raw-index
reflection used to match the window convention. -/
noncomputable def reflectedPhaseTranslateLp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (z : TwoIndex) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z)).toContinuousLinearMap

/-- The finite phase cutoffs to which general-`p` window transference applies. -/
noncomputable def reflectedCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (s : Finset TwoIndex) (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑ z ∈ s, reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z

/-- The untruncated raw-index phase series at a finite exponent. -/
noncomputable def reflectedSeriesLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : TwoIndex, reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z

/-- The complementary translated-vector series. -/
noncomputable def reflectedComplementLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (s : Finset TwoIndex) (μ : ℝ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : {z // z ∉ s}, reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z

lemma summable_reflectedPhaseLp_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun z => reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z) := by
  apply Summable.of_norm_bounded (summable_reflectedMassiveB1A2Kernel hμ).norm
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

lemma summable_reflectedComplementLp_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} =>
      reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z) := by
  have hnorm : Summable (fun z : {z // z ∉ s} =>
      ‖reflectedMassiveB1A2Kernel μ z‖) :=
    (summable_reflectedMassiveB1A2Kernel hμ).norm.subtype _
  apply Summable.of_norm_bounded hnorm
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

lemma reflectedCutoffLp_add_complement (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    reflectedCutoffLpOperator D p s μ + reflectedComplementLpOperator D p s μ =
      reflectedSeriesLpOperator D p μ := by
  exact (summable_reflectedPhaseLp_terms D p hμ).sum_add_tsum_subtype_compl s

/-- The phase operator-series error is the reflected complementary `ℓ¹` tail. -/
theorem norm_reflectedSeriesLp_sub_cutoff_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) (s : Finset TwoIndex) :
    ‖reflectedSeriesLpOperator D p μ - reflectedCutoffLpOperator D p s μ‖ ≤
      reflectedTail μ s := by
  have heq : reflectedSeriesLpOperator D p μ - reflectedCutoffLpOperator D p s μ =
      reflectedComplementLpOperator D p s μ := by
    rw [← reflectedCutoffLp_add_complement D p hμ s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded
    ((summable_reflectedMassiveB1A2Kernel hμ).norm.subtype _).hasSum
  intro z
  calc
    ‖reflectedMassiveB1A2Kernel μ z • reflectedPhaseTranslateLp D p z‖ =
        ‖reflectedMassiveB1A2Kernel μ z‖ * ‖reflectedPhaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖reflectedMassiveB1A2Kernel μ z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖reflectedMassiveB1A2Kernel μ z‖ := mul_one _

/-- Sharp-support cutoffs converge to the actual untruncated series in
operator norm; this is not merely pointwise formal convergence. -/
theorem tendsto_reflectedCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : Finset TwoIndex => reflectedCutoffLpOperator D p s μ)
      atTop (𝓝 (reflectedSeriesLpOperator D p μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun s => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using norm_reflectedSeriesLp_sub_cutoff_le D p hμ s)
  exact tendsto_reflectedTail μ

/-- The reindexed raw series is literally the actual phase convolution.  The
reflection dictionary is `massiveB1A2Kernel μ (-z)` on `TwoIndex`, without
conjugation or an assumed kernel symmetry. -/
theorem reflectedSeriesLpOperator_eq_actual (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) :
    reflectedSeriesLpOperator D p μ =
      convolutionOperator D (p : ℝ≥0∞) (massiveB1A2LatticeKernel μ) := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold reflectedSeriesLpOperator convolutionOperator reflectedPhaseTranslateLp
  rw [← q.tsum_eq (fun w : Lattice =>
    massiveB1A2LatticeKernel μ w • (translateLp D (p : ℝ≥0∞) w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, reflectedMassiveB1A2Kernel, rawReflect, twoIndexLattice,
    massiveB1A2LatticeKernel]
  rw [hneg]

/-- AE representative of a finite phase cutoff, in exactly the form required
by the general finite-window transference theorem. -/
theorem coeFn_reflectedCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (μ : ℝ) (s : Finset TwoIndex)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (reflectedCutoffLpOperator D p s μ v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s (reflectedMassiveB1A2Kernel μ)) s v := by
  have happly : reflectedCutoffLpOperator D p s μ v =
      ∑ z ∈ s, reflectedMassiveB1A2Kernel μ z •
        translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v := by
    simp [reflectedCutoffLpOperator, reflectedPhaseTranslateLp]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D,
        (reflectedMassiveB1A2Kernel μ z •
          translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
          reflectedMassiveB1A2Kernel μ z *
            (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (reflectedMassiveB1A2Kernel μ z)
      (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => reflectedMassiveB1A2Kernel μ z •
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
action, at `b1A2RawStrongConstant p + reflectedTail`. -/
theorem eLpNorm_reflectedCutoffLp_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    eLpNorm (reflectedCutoffLpOperator D p s μ v : Ω → ℂ) (p : ℝ≥0∞) (law D) ≤
      ((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) *
        eLpNorm (v : Ω → ℂ) (p : ℝ≥0∞) (law D) := by
  have hraw0 := hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hp
  have hraw : HasStrongType (kernelConvolution (reflectedMassiveB1A2Kernel μ))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      (b1A2RawStrongConstant p : ℝ≥0∞) := by
    simpa only [reflectedMassiveB1A2Kernel] using
      hasStrongType_kernelConvolution_rawReflect (p : ℝ≥0∞) hraw0
  have hcut : HasStrongType
      (kernelConvolution (cutoffCoefficient s (reflectedMassiveB1A2Kernel μ)))
      (p : ℝ≥0∞) (p : ℝ≥0∞) Measure.count Measure.count
      ((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) :=
    hasStrongType_cutoffCoefficient_add_tail (p : ℝ≥0∞)
      (summable_reflectedMassiveB1A2Kernel hμ) hraw s
  have hstrong := hasStrongType_phase_twoIndex_finite_support D
    (C := (b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s))
    (by finiteness) (p := p) (by exact_mod_cast (show p ≠ 0 by positivity)) s hcut (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_reflectedCutoffLpOperator D p μ s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm form of the finite phase cutoff estimate. -/
theorem norm_reflectedCutoffLpOperator_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖reflectedCutoffLpOperator D p s μ v‖ ≤
      ((b1A2RawStrongConstant p : ℝ) + reflectedTail μ s) * ‖v‖ := by
  have hbound := eLpNorm_reflectedCutoffLp_le D p hp hμ s v
  have htop : (((b1A2RawStrongConstant p : ℝ≥0∞) + ENNReal.ofReal (reflectedTail μ s)) *
      eLpNorm (v : Ω → ℂ) (p : ℝ≥0∞) (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (reflectedTail_nonneg μ s), ENNReal.coe_toReal] at hreal
  simpa only [Lp.norm_def] using hreal

/-- Operator-norm form of the finite cutoff estimate. -/
theorem norm_reflectedCutoffLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (s : Finset TwoIndex) :
    ‖reflectedCutoffLpOperator D p s μ‖ ≤
      (b1A2RawStrongConstant p : ℝ) + reflectedTail μ s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (by positivity) (reflectedTail_nonneg μ s))
  exact norm_reflectedCutoffLpOperator_apply_le D p hp hμ s

/-- The exact raw strong constant survives the vanishing-tail limit. -/
theorem norm_reflectedSeriesLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖reflectedSeriesLpOperator D p μ‖ ≤ b1A2RawStrongConstant p := by
  have hright : Tendsto (fun s : Finset TwoIndex =>
      (b1A2RawStrongConstant p : ℝ) + reflectedTail μ s) atTop
      (𝓝 ((b1A2RawStrongConstant p : ℝ) + (0 : ℝ))) :=
    (tendsto_reflectedTail μ).const_add (b1A2RawStrongConstant p : ℝ)
  have h := le_of_tendsto_of_tendsto' (tendsto_reflectedCutoffLpOperator D p hμ).norm
    hright (fun s => norm_reflectedCutoffLpOperator_le D p hp hμ s)
  simpa using h

/-- **Actual untruncated massive `b₁A₂` phase-action estimate for every
finite `1 < p < ∞`.**  No mass-dependent `64 / μ` surrogate is used. -/
theorem norm_convolutionOperator_massiveB1A2_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (massiveB1A2LatticeKernel μ)‖ ≤
      b1A2RawStrongConstant p := by
  rw [← reflectedSeriesLpOperator_eq_actual D p μ]
  exact norm_reflectedSeriesLpOperator_le D p hp hμ

/-- Observable-level form of the untruncated finite-`p` estimate. -/
theorem norm_convolutionOperator_massiveB1A2_apply_le_rawStrongConstant
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (massiveB1A2LatticeKernel μ) v‖ ≤
      (b1A2RawStrongConstant p : ℝ) * ‖v‖ :=
  (convolutionOperator D (p : ℝ≥0∞) (massiveB1A2LatticeKernel μ)).le_of_opNorm_le
    (norm_convolutionOperator_massiveB1A2_le_rawStrongConstant D p hp hμ) v

/-- AE identification of the limiting raw-index series with the literal
pointwise lattice convolution.  Coupled with
`reflectedSeriesLpOperator_eq_actual`, this identifies the actual phase
operator, not just its finite cutoffs. -/
theorem coeFn_reflectedSeriesLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (reflectedSeriesLpOperator D p μ v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice, massiveB1A2LatticeKernel μ z * v (augTranslate z x) := by
  rw [reflectedSeriesLpOperator_eq_actual D p μ]
  exact coeFn_convolutionOperator D (p : ℝ≥0∞) (summable_massiveB1A2LatticeKernel hμ) v

/-- The same AE representative stated directly for the actual operator. -/
theorem coeFn_convolutionOperator_massiveB1A2_lp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (convolutionOperator D (p : ℝ≥0∞) (massiveB1A2LatticeKernel μ) v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice, massiveB1A2LatticeKernel μ z * v (augTranslate z x) :=
  coeFn_convolutionOperator D (p : ℝ≥0∞) (summable_massiveB1A2LatticeKernel hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedLp
