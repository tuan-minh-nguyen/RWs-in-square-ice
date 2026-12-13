import SquareIce.Analysis.Multipliers.RawConvolutionYoung
import SquareIce.Analysis.Multipliers.StreamGradientB2A1VectorLp
import SquareIce.InfiniteVolume.PhaseTwoIndexTransference

/-!
# Genuine phase `L²` correctors for the `b₁A₂` and `b₂A₁` rows

For a raw summable kernel `K`, the operator
`∑' z, K z • T_{-z}` is approximated by finite-support operators. Finite
transference and the complementary `ℓ¹` tail give the full raw strong `(2,2)`
constant in the limit. Reindexing by `z ↦ -z` identifies the limiting
operator with a literal phase `convolutionOperator`; this is not a raw or a
truncated statement.

The four applications are the actual face entries of `D u₂` in rows zero and
two (`b₁A₂`) and of `D u₁` in rows one and three (`b₂A₁`). Each coefficient is
a signed translated reflection of its raw kernel. The signed raw shift used
by the transference orientation preserves the raw constant and contributes
exactly its scalar norm. Thus every entry has mass-independent bound
`2 * faceScale`, and each two-row sum has bound `4 * faceScale`.

This file does not treat the `b₁A₁`/`b₂A₂` rows, infer a vector `eq:mul1`
estimate, or make any off-`L²` claim.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open MassiveMultiplier.StreamGradientAssembly

noncomputable section

set_option maxHeartbeats 800000

/-- Raw complementary `ℓ¹` tail. -/
noncomputable def rawTail (K : TwoIndex → ℂ) (s : Finset TwoIndex) : ℝ :=
  ∑' z : {z // z ∉ s}, ‖K z‖

lemma rawTail_nonneg (K : TwoIndex → ℂ) (s : Finset TwoIndex) : 0 ≤ rawTail K s :=
  tsum_nonneg fun _ => norm_nonneg _

lemma tendsto_rawTail (K : TwoIndex → ℂ) : Tendsto (rawTail K) atTop (𝓝 0) :=
  tendsto_tsum_compl_atTop_zero (fun z => ‖K z‖)

/-- Negative-index phase translation, matching finite-action transference. -/
noncomputable def negativePhaseTranslate (D : StationaryModel) (z : TwoIndex) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  (translateLp D 2 (-twoIndexLattice z)).toContinuousLinearMap

/-- The untruncated negative-index phase series. -/
noncomputable def phaseSeriesOperator (D : StationaryModel) (K : TwoIndex → ℂ) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z, K z • negativePhaseTranslate D z

/-- Its sharp finite-support cutoff. -/
noncomputable def phaseCutoffOperator (D : StationaryModel)
    (s : Finset TwoIndex) (K : TwoIndex → ℂ) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑ z ∈ s, K z • negativePhaseTranslate D z

/-- The complementary translated-operator series. -/
noncomputable def phaseComplementOperator (D : StationaryModel)
    (s : Finset TwoIndex) (K : TwoIndex → ℂ) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑' z : {z // z ∉ s}, K z • negativePhaseTranslate D z

lemma summable_negativePhase_terms (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) : Summable (fun z => K z • negativePhaseTranslate D z) := by
  apply Summable.of_norm_bounded hK.norm
  intro z
  calc
    ‖K z • negativePhaseTranslate D z‖ = ‖K z‖ * ‖negativePhaseTranslate D z‖ :=
      norm_smul _ _
    _ ≤ ‖K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖K z‖ := by simp

lemma summable_negativePhase_complement_terms (D : StationaryModel)
    {K : TwoIndex → ℂ} (hK : Summable K) (s : Finset TwoIndex) :
    Summable (fun z : {z // z ∉ s} => K z • negativePhaseTranslate D z) := by
  apply Summable.of_norm_bounded (hK.norm.subtype _)
  intro z
  calc
    ‖K z • negativePhaseTranslate D z‖ = ‖K z‖ * ‖negativePhaseTranslate D z‖ :=
      norm_smul _ _
    _ ≤ ‖K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖K (z : TwoIndex)‖ := by simp

lemma phaseCutoff_add_complement (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) (s : Finset TwoIndex) :
    phaseCutoffOperator D s K + phaseComplementOperator D s K =
      phaseSeriesOperator D K :=
  (summable_negativePhase_terms D hK).sum_add_tsum_subtype_compl s

/-- The operator-series error is bounded by the raw tail, not by a crude
mass-dependent heat-kernel estimate. -/
theorem norm_phaseSeries_sub_cutoff_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) (s : Finset TwoIndex) :
    ‖phaseSeriesOperator D K - phaseCutoffOperator D s K‖ ≤ rawTail K s := by
  have heq : phaseSeriesOperator D K - phaseCutoffOperator D s K =
      phaseComplementOperator D s K := by
    rw [← phaseCutoff_add_complement D hK s]
    abel
  rw [heq]
  apply tsum_of_norm_bounded (hK.norm.subtype _).hasSum
  intro z
  calc
    ‖K z • negativePhaseTranslate D z‖ = ‖K z‖ * ‖negativePhaseTranslate D z‖ :=
      norm_smul _ _
    _ ≤ ‖K z‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = ‖K z‖ := by simp

/-- The genuine cutoffs converge in operator norm to the full phase series. -/
theorem tendsto_phaseCutoffOperator (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) :
    Tendsto (fun s : Finset TwoIndex => phaseCutoffOperator D s K)
      atTop (𝓝 (phaseSeriesOperator D K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun s => by simpa only [norm_sub_rev] using norm_phaseSeries_sub_cutoff_le D hK s)
  exact tendsto_rawTail K

/-- AE representative of a genuine finite phase cutoff. -/
theorem coeFn_phaseCutoffOperator (D : StationaryModel) (K : TwoIndex → ℂ)
    (s : Finset TwoIndex) (v : Lp ℂ 2 (law D)) :
    (phaseCutoffOperator D s K v : Ω → ℂ) =ᵐ[law D]
      finiteActionConvolution (cutoffCoefficient s K) s v := by
  have happly : phaseCutoffOperator D s K v =
      ∑ z ∈ s, K z • translateLp D 2 (-twoIndexLattice z) v := by
    simp [phaseCutoffOperator, negativePhaseTranslate]
  rw [happly]
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ x ∂law D, (translateLp D 2 (-twoIndexLattice z) v) x =
        v (augTranslate (-twoIndexLattice z) x) := fun z =>
    coeFn_translateLp D 2 (-twoIndexLattice z) v
  have hsmul : ∀ z : TwoIndex, ∀ᵐ x ∂law D,
      (K z • translateLp D 2 (-twoIndexLattice z) v) x =
        K z * (translateLp D 2 (-twoIndexLattice z) v) x := fun z => by
    filter_upwards [Lp.coeFn_smul (K z)
      (translateLp D 2 (-twoIndexLattice z) v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun z => K z • translateLp D 2 (-twoIndexLattice z) v),
    ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul] with x hsum htrans hmul
  rw [hsum]
  unfold finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  rw [hmul z, htrans z]
  simp only [cutoffCoefficient, hz, if_pos]
  rfl

/-- Every finite cutoff has the full raw constant plus its complementary tail. -/
theorem eLpNorm_phaseCutoff_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) (s : Finset TwoIndex)
    (v : Lp ℂ 2 (law D)) :
    eLpNorm (phaseCutoffOperator D s K v : Ω → ℂ) 2 (law D) ≤
      (((C : ℝ≥0∞) + ENNReal.ofReal (rawTail K s)) *
        eLpNorm (v : Ω → ℂ) 2 (law D)) := by
  have hrawCut : HasStrongType (discreteConvolution (cutoffCoefficient s K)) 2 2
      Measure.count Measure.count
      (((C : ℝ≥0∞) + ENNReal.ofReal (rawTail K s))) := by
    change HasStrongType (kernelConvolution (cutoffCoefficient s K)) 2 2
      Measure.count Measure.count ((C : ℝ≥0∞) + ENNReal.ofReal (rawTail K s))
    simpa only [rawTail] using hasStrongType_cutoffCoefficient_add_tail 2 hK hraw s
  have hstrong := hasStrongType_finiteActionConvolution_twoIndex
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    (by finiteness) s hrawCut (by
      intro z hz
      simp [cutoffCoefficient, hz])
  rw [eLpNorm_congr_ae (coeFn_phaseCutoffOperator D K s v)]
  exact (hstrong (v : Ω → ℂ) (Lp.memLp v)).2

/-- Real-norm form of the finite phase estimate. -/
theorem norm_phaseCutoffOperator_apply_le (D : StationaryModel)
    {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) (s : Finset TwoIndex)
    (v : Lp ℂ 2 (law D)) :
    ‖phaseCutoffOperator D s K v‖ ≤ ((C : ℝ) + rawTail K s) * ‖v‖ := by
  have hbound := eLpNorm_phaseCutoff_le D hK hraw s v
  have htop : (((C : ℝ≥0∞) + ENNReal.ofReal (rawTail K s)) *
      eLpNorm (v : Ω → ℂ) 2 (law D)) ≠ ∞ := by
    finiteness [(Lp.memLp v).eLpNorm_ne_top]
  have hreal := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (rawTail_nonneg K s)] at hreal
  simpa only [Lp.norm_def, ENNReal.coe_toReal] using hreal

/-- Operator-norm form of the finite estimate. -/
theorem norm_phaseCutoffOperator_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) (s : Finset TwoIndex) :
    ‖phaseCutoffOperator D s K‖ ≤ (C : ℝ) + rawTail K s := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg C.coe_nonneg (rawTail_nonneg K s))
  exact norm_phaseCutoffOperator_apply_le D hK hraw s

/-- **Generic actual phase closure:** finite transference and the vanishing
raw tail recover exactly the raw strong `L²` constant. -/
theorem norm_phaseSeriesOperator_le (D : StationaryModel) {K : TwoIndex → ℂ}
    (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) :
    ‖phaseSeriesOperator D K‖ ≤ (C : ℝ) := by
  have hright : Tendsto (fun s : Finset TwoIndex => (C : ℝ) + rawTail K s)
      atTop (𝓝 ((C : ℝ) + (0 : ℝ))) := (tendsto_rawTail K).const_add (C : ℝ)
  have h := le_of_tendsto_of_tendsto' (tendsto_phaseCutoffOperator D hK).norm
    hright (fun s => norm_phaseCutoffOperator_le D hK hraw s)
  simpa using h

/-- The literal lattice coefficient obtained after the phase-series index
reversal `w = -twoIndexLattice z`. -/
def reflectedRawLatticeKernel (K : TwoIndex → ℂ) (w : Lattice) : ℂ :=
  K (-((finTwoArrowEquiv ℤ).symm w))

/-- The full phase series is the actual `convolutionOperator` of the literal
reflected coefficient. No identification is made only at finite cutoffs. -/
theorem phaseSeriesOperator_eq_actual (D : StationaryModel) (K : TwoIndex → ℂ) :
    phaseSeriesOperator D K =
      convolutionOperator D 2 (reflectedRawLatticeKernel K) := by
  let q : TwoIndex ≃ Lattice := (finTwoArrowEquiv ℤ).trans (Equiv.neg Lattice)
  unfold phaseSeriesOperator convolutionOperator negativePhaseTranslate
    reflectedRawLatticeKernel
  rw [← q.tsum_eq (fun w : Lattice => K (-((finTwoArrowEquiv ℤ).symm w)) •
    (translateLp D 2 w).toContinuousLinearMap)]
  apply tsum_congr
  intro z
  have hz : z = ![z 0, z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz]
  simp [q, twoIndexLattice]

/-- Actual operator-norm bound for a reflected raw lattice coefficient. -/
theorem norm_convolutionOperator_reflectedRawLatticeKernel_le
    (D : StationaryModel) {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) :
    ‖convolutionOperator D 2 (reflectedRawLatticeKernel K)‖ ≤ (C : ℝ) := by
  rw [← phaseSeriesOperator_eq_actual D K]
  exact norm_phaseSeriesOperator_le D hK hraw

/-- Scalar multiple of the raw positive shift `K(z+a)`. -/
def scaledRawShift (c : ℂ) (a : TwoIndex) (K : TwoIndex → ℂ) : TwoIndex → ℂ :=
  fun z => c * K (z + a)

lemma summable_scaledRawShift {K : TwoIndex → ℂ} (hK : Summable K)
    (c : ℂ) (a : TwoIndex) : Summable (scaledRawShift c a K) := by
  have hshift : Summable (fun z => K (z + a)) := by
    have heq : (fun z => K (z + a)) = K ∘ (Equiv.addRight a) := rfl
    rw [heq]
    exact (Equiv.addRight a).summable_iff.mpr hK
  exact hshift.mul_left c

lemma kernelConvolution_scaledRawShift (c : ℂ) (a : TwoIndex)
    (K f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (scaledRawShift c a K) f n =
      c * kernelConvolution K f (n + a) := by
  unfold kernelConvolution scaledRawShift
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have hidx : n - m + a = n + a - m := by abel
  rw [hidx]
  ring

/-- Positive raw shifts preserve every strong bound; scalar multiplication
contributes exactly `‖c‖ₑ`. -/
theorem hasStrongType_scaledRawShift {p C : ℝ≥0∞} {K : TwoIndex → ℂ}
    (hraw : HasStrongType (kernelConvolution K) p p Measure.count Measure.count C)
    (c : ℂ) (a : TwoIndex) :
    HasStrongType (kernelConvolution (scaledRawShift c a K)) p p
      Measure.count Measure.count (‖c‖ₑ * C) := by
  let τ : TwoIndex → TwoIndex := fun n => n + a
  have hτ : MeasurePreserving τ Measure.count Measure.count := by
    exact measurePreserving_count_of_bijective (Equiv.addRight a).bijective
  intro f hf
  have hout := hraw f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hfun : kernelConvolution (scaledRawShift c a K) f =
      c • ((kernelConvolution K f) ∘ τ) := by
    funext n
    exact kernelConvolution_scaledRawShift c a K f n
  rw [hfun, eLpNorm_const_smul]
  calc
    ‖c‖ₑ * eLpNorm ((kernelConvolution K f) ∘ τ) p Measure.count =
        ‖c‖ₑ * eLpNorm (kernelConvolution K f) p Measure.count := by
      rw [eLpNorm_comp_measurePreserving hout.1 hτ]
    _ ≤ ‖c‖ₑ * (C * eLpNorm f p Measure.count) :=
      mul_le_mul_of_nonneg_left hout.2 (by simp)
    _ = (‖c‖ₑ * C) * eLpNorm f p Measure.count := (mul_assoc _ _ _).symm

/-- Generic signed-shift version of the actual phase estimate. -/
theorem norm_convolutionOperator_scaledRawShift_le
    (D : StationaryModel) {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count (C : ℝ≥0∞)) (c : ℂ) (a : TwoIndex) :
    ‖convolutionOperator D 2
      (reflectedRawLatticeKernel (scaledRawShift c a K))‖ ≤ ‖c‖ * (C : ℝ) := by
  have hstrong : HasStrongType (kernelConvolution (scaledRawShift c a K)) 2 2
      Measure.count Measure.count ((‖c‖₊ * C : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
      hasStrongType_scaledRawShift hraw c a
  simpa only [NNReal.coe_mul, coe_nnnorm] using
    norm_convolutionOperator_reflectedRawLatticeKernel_le D
      (summable_scaledRawShift hK c a) hstrong

end

end SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2
