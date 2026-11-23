import SquareIce.InfiniteVolume.MassiveB1A2UntruncatedL2
import SquareIce.InfiniteVolume.GeneralPPhaseTransference

/-!
# Kernel-generic untruncated finite-`p` phase-action transference

This is the generic analogue of the specialized B1A2 closure. A summable raw
kernel with a strong `(p,p)` counting-measure estimate transfers to the actual
stationary phase action with exactly the same real constant. The proof uses
finite sharp cutoffs, explicit complementary `ℓ¹` tails, and convergence in
continuous-operator norm. The limiting operator is identified with the
literal lattice `convolutionOperator`; it is not a truncated substitute.

The statement is for one raw convolution channel. It does not supply a raw
multiplier estimate, mass uniformity, a vector `PiLp` bound, `thm:main`, or
`qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

noncomputable section

set_option maxHeartbeats 800000

/-- Raw-index phase translations at a finite NNReal exponent. -/
noncomputable def phaseTranslateLp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (z : TwoIndex) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z)).toContinuousLinearMap

/-- Generic untruncated raw-index phase series. The plain raw reflection is
required by the negative translations in raw window transference. -/
noncomputable def phaseSeriesLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (K : TwoIndex → ℂ) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : TwoIndex, rawReflect K z • phaseTranslateLp D p z

/-- Sharp finite cutoffs of the generic raw-index phase series. -/
noncomputable def phaseCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (K : TwoIndex → ℂ) (s : Finset TwoIndex) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑ z ∈ s, rawReflect K z • phaseTranslateLp D p z

/-- Complementary translated-vector series of a generic raw kernel. -/
noncomputable def phaseComplementLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (K : TwoIndex → ℂ) (s : Finset TwoIndex) :
    Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D) :=
  ∑' z : {z // z ∉ s}, rawReflect K z • phaseTranslateLp D p z

/-- Complementary raw reflected `ℓ¹` weight. -/
noncomputable def phaseLpTail (K : TwoIndex → ℂ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖rawReflect K z‖

lemma phaseLpTail_nonneg (K : TwoIndex → ℂ) (s : Finset TwoIndex) :
    0 ≤ phaseLpTail K s :=
  tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_phaseLpTail (K : TwoIndex → ℂ) :
    Tendsto (phaseLpTail K) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖rawReflect K z‖)

lemma summable_phaseLp_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K : TwoIndex → ℂ} (hK : Summable K) :
    Summable (fun z => rawReflect K z • phaseTranslateLp D p z) := by
  apply Summable.of_norm_bounded (summable_rawReflect hK).norm
  intro z
  calc
    ‖rawReflect K z • phaseTranslateLp D p z‖ =
        ‖rawReflect K z‖ * ‖phaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

lemma summable_phaseLp_complement_terms (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K : TwoIndex → ℂ} (hK : Summable K)
    (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} =>
      rawReflect K z • phaseTranslateLp D p z) := by
  apply Summable.of_norm_bounded ((summable_rawReflect hK).norm.subtype _)
  intro z
  calc
    ‖rawReflect K z • phaseTranslateLp D p z‖ =
        ‖rawReflect K z‖ * ‖phaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

lemma phaseLpCutoff_add_complement (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K : TwoIndex → ℂ} (hK : Summable K)
    (s : Finset TwoIndex) :
    phaseCutoffLpOperator D p K s + phaseComplementLpOperator D p K s =
      phaseSeriesLpOperator D p K := by
  exact (summable_phaseLp_terms D p hK).sum_add_tsum_subtype_compl s

/-- The operator-series approximation error is bounded by the exact
complementary reflected `ℓ¹` tail. -/
theorem norm_phaseSeriesLp_sub_cutoff_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K : TwoIndex → ℂ} (hK : Summable K)
    (s : Finset TwoIndex) :
    ‖phaseSeriesLpOperator D p K - phaseCutoffLpOperator D p K s‖ ≤
      phaseLpTail K s := by
  have heq : phaseSeriesLpOperator D p K - phaseCutoffLpOperator D p K s =
      phaseComplementLpOperator D p K s := by
    rw [← phaseLpCutoff_add_complement D p hK s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded ((summable_rawReflect hK).norm.subtype _).hasSum
  intro z
  calc
    ‖rawReflect K z • phaseTranslateLp D p z‖ =
        ‖rawReflect K z‖ * ‖phaseTranslateLp D p z‖ := norm_smul _ _
    _ ≤ ‖rawReflect K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖rawReflect K z‖ := mul_one _

/-- Sharp finite cutoffs converge in continuous-operator norm. -/
theorem tendsto_phaseCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K : TwoIndex → ℂ} (hK : Summable K) :
    Tendsto (phaseCutoffLpOperator D p K) atTop
      (𝓝 (phaseSeriesLpOperator D p K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using
      norm_phaseSeriesLp_sub_cutoff_le D p hK s)
  exact tendsto_phaseLpTail K

/-- Reindexing the generic phase series gives the literal lattice operator.
The supplied identity is the raw/lattice dictionary; no kernel symmetry is
assumed. -/
theorem phaseSeriesLpOperator_eq_actual (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (K : TwoIndex → ℂ) (KLat : Lattice → ℂ)
    (hrepr : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z)) :
    phaseSeriesLpOperator D p K = convolutionOperator D (p : ℝ≥0∞) KLat := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold phaseSeriesLpOperator convolutionOperator phaseTranslateLp
  rw [← q.tsum_eq (fun w : Lattice =>
    KLat w • (translateLp D (p : ℝ≥0∞) w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  simp [q, rawReflect, twoIndexLattice, hrepr]
  rw [hneg]

/-- AE representative of a finite phase cutoff in the exact form used by
finite-window transference. -/
theorem coeFn_phaseCutoffLpOperator (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (K : TwoIndex → ℂ) (s : Finset TwoIndex)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (phaseCutoffLpOperator D p K s v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s (rawReflect K)) s v := by
  have happly : phaseCutoffLpOperator D p K s v =
      ∑ z ∈ s, rawReflect K z • translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v := by
    simp [phaseCutoffLpOperator, phaseTranslateLp]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex, ∀ᵐ x ∂law D,
      (rawReflect K z • translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x =
        rawReflect K z * (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (rawReflect K z)
      (translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => rawReflect K z • translateLp D (p : ℝ≥0∞) (-twoIndexLattice z) v),
    ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  rw [hmul z, htrans z]
  simp only [cutoffCoefficient, hz, if_pos]
  rfl

/-- Every finite phase cutoff inherits its raw strong constant plus the exact
complementary reflected `ℓ¹` tail. -/
theorem eLpNorm_phaseCutoffLp_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count C) (s : Finset TwoIndex)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    eLpNorm (phaseCutoffLpOperator D p K s v : Ω → ℂ) p (law D) ≤
      (C + ENNReal.ofReal (phaseLpTail K s)) * eLpNorm (v : Ω → ℂ) p (law D) := by
  have hraw' : HasStrongType (kernelConvolution (rawReflect K)) p p
      Measure.count Measure.count C := hasStrongType_kernelConvolution_rawReflect p hraw
  have hcut : HasStrongType (kernelConvolution (cutoffCoefficient s (rawReflect K)))
      p p Measure.count Measure.count (C + ENNReal.ofReal (phaseLpTail K s)) :=
    hasStrongType_cutoffCoefficient_add_tail p (summable_rawReflect hK) hraw' s
  have hstrong := hasStrongType_phase_twoIndex_finite_support D
    (C := C + ENNReal.ofReal (phaseLpTail K s)) (by finiteness) hp s hcut (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_phaseCutoffLpOperator D p K s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm finite cutoff estimate, with a finite NNReal raw constant. -/
theorem norm_phaseCutoffLpOperator_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (C : ℝ≥0∞)) (s : Finset TwoIndex)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseCutoffLpOperator D p K s v‖ ≤ ((C : ℝ) + phaseLpTail K s) * ‖v‖ := by
  have hbound := eLpNorm_phaseCutoffLp_le D p hp hK (by finiteness) hraw s v
  have htop : (((C : ℝ≥0∞) + ENNReal.ofReal (phaseLpTail K s)) *
      eLpNorm (v : Ω → ℂ) p (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (phaseLpTail_nonneg K s), ENNReal.coe_toReal] at hreal
  simpa only [Lp.norm_def] using hreal

/-- Operator-norm form of the finite cutoff estimate. -/
theorem norm_phaseCutoffLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (C : ℝ≥0∞)) (s : Finset TwoIndex) :
    ‖phaseCutoffLpOperator D p K s‖ ≤ (C : ℝ) + phaseLpTail K s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg C.coe_nonneg (phaseLpTail_nonneg K s))
  exact norm_phaseCutoffLpOperator_apply_le D p hp hK hraw s

/-- The exact finite raw strong constant survives the vanishing-tail limit. -/
theorem norm_phaseSeriesLpOperator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (C : ℝ≥0∞)) :
    ‖phaseSeriesLpOperator D p K‖ ≤ (C : ℝ) := by
  have hright : Tendsto (fun s : Finset TwoIndex => (C : ℝ) + phaseLpTail K s)
      atTop (𝓝 ((C : ℝ) + (0 : ℝ))) := (tendsto_phaseLpTail K).const_add (C : ℝ)
  have h := le_of_tendsto_of_tendsto' (tendsto_phaseCutoffLpOperator D p hK).norm
    hright (fun s => norm_phaseCutoffLpOperator_le D p hp hK hraw s)
  simpa using h

/-- **Generic actual untruncated finite-`p` phase-action transference.** The
latter identity fixes the exact raw/lattice dictionary and positive translation
orientation. -/
theorem norm_convolutionOperator_le_of_rawStrong (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (C : ℝ≥0∞)) (KLat : Lattice → ℂ)
    (hrepr : ∀ z, KLat z = K ((finTwoArrowEquiv ℤ).symm z)) :
    ‖convolutionOperator D (p : ℝ≥0∞) KLat‖ ≤ (C : ℝ) := by
  rw [← phaseSeriesLpOperator_eq_actual D p K KLat hrepr]
  exact norm_phaseSeriesLpOperator_le D p hp hK hraw

/-- AE pointwise lattice-series representation of the actual summable lattice
kernel (not merely one of its finite cutoffs). -/
theorem coeFn_convolutionOperator_of_summable_lattice (D : StationaryModel)
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] {KLat : Lattice → ℂ}
    (hKLat : Summable KLat) (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (convolutionOperator D (p : ℝ≥0∞) KLat v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice, KLat z * v (augTranslate z x) := by
  exact coeFn_convolutionOperator D (p : ℝ≥0∞) hKLat v

end

end SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
