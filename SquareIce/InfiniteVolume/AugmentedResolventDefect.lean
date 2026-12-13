import SquareIce.InfiniteVolume.StreamResolventMultiplier
import SquareIce.Analysis.Heat.MassiveResolventGenerating

/-!
# Two-sided massive Green resolvents and their mass defect

On the actual checkerboard-phase-augmented law, the massive walk convolution
is a two-sided inverse of `μI + D*D` on every `Lᵖ`, `1 ≤ p`. The previously
proved right-inverse identity and translation covariance give the left-inverse
identity. We then prove the exact two-mass resolvent identity and transfer
the literal Green-mass formula `∑ G_μ = μ⁻¹` to an operator-norm bound.

The resulting defect estimate is valid on the original augmented product
carrier and retains both masses. It is not a scalar `L²` energy identity,
a Mikhlin theorem, or a claim about `qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat

noncomputable section

/-- The literal massive Green coefficient is nonnegative. Integrability is
not needed for this pointwise assertion (a nonintegrable Bochner integral is
zero in Lean). -/
lemma massiveWalkKernel_nonneg (μ : ℝ) (z : Lattice) :
    0 ≤ massiveWalkKernel μ z := by
  unfold massiveWalkKernel
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (Real.exp_nonneg _)
    (productKernel_classicalWalkKernel_nonneg hs.le z)

/-- Exact `ℓ¹` norm of the complexified massive Green kernel. -/
theorem tsum_norm_complexWalkKernel {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖complexWalkKernel μ z‖) = μ⁻¹ := by
  calc
    (∑' z, ‖complexWalkKernel μ z‖) = ∑' z, massiveWalkKernel μ z := by
      apply tsum_congr
      intro z
      rw [complexWalkKernel, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (massiveWalkKernel_nonneg μ z)]
    _ = μ⁻¹ := tsum_massiveWalkKernel hμ

/-- Total-mass transfer bound for the actual augmented Green convolution,
at every `Lᵖ` exponent with `1 ≤ p`. -/
theorem norm_walkResolvent_le_inv {μ : ℝ} (hμ : 0 < μ)
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖walkResolvent D p μ‖ ≤ μ⁻¹ := by
  rw [walkResolvent]
  exact (norm_convolutionOperator_le D p (summable_complexWalkKernel hμ)).trans_eq
    (tsum_norm_complexWalkKernel hμ)

/-- Pointwise form of the total-mass transfer bound. -/
theorem norm_walkResolvent_apply_le_inv {μ : ℝ} (hμ : 0 < μ)
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (law D)) :
    ‖walkResolvent D p μ v‖ ≤ μ⁻¹ * ‖v‖ := by
  exact (walkResolvent D p μ).le_of_opNorm_le (norm_walkResolvent_le_inv hμ D p) v

/-- The Green resolvent commutes with the massive operator on the left as
well as on the right. -/
theorem walkResolvent_phaseMassiveOperator_apply
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ p (law D)) :
    walkResolvent D p μ (phaseMassiveOperator D p μ v) = v := by
  have hG := summable_complexWalkKernel hμ
  have hcomm (a : Lattice) := convolutionOperator_comp_translate_comm D p a hG
  have hmass :
      walkResolvent D p μ (phaseMassiveOperator D p μ v) =
        phaseMassiveOperator D p μ (walkResolvent D p μ v) := by
    simp only [phaseMassiveOperator, phaseDirichlet, walkResolvent,
      add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul,
      ContinuousLinearMap.id_apply]
    rw [show convolutionOperator D p (complexWalkKernel μ)
          ((translateLp D p (step 0)).toContinuousLinearMap v) =
        (translateLp D p (step 0)).toContinuousLinearMap
          (convolutionOperator D p (complexWalkKernel μ) v) from
      congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) (hcomm (step 0))]
    rw [show convolutionOperator D p (complexWalkKernel μ)
          ((translateLp D p (-step 0)).toContinuousLinearMap v) =
        (translateLp D p (-step 0)).toContinuousLinearMap
          (convolutionOperator D p (complexWalkKernel μ) v) from
      congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) (hcomm (-step 0))]
    rw [show convolutionOperator D p (complexWalkKernel μ)
          ((translateLp D p (step 1)).toContinuousLinearMap v) =
        (translateLp D p (step 1)).toContinuousLinearMap
          (convolutionOperator D p (complexWalkKernel μ) v) from
      congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) (hcomm (step 1))]
    rw [show convolutionOperator D p (complexWalkKernel μ)
          ((translateLp D p (-step 1)).toContinuousLinearMap v) =
        (translateLp D p (-step 1)).toContinuousLinearMap
          (convolutionOperator D p (complexWalkKernel μ) v) from
      congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v) (hcomm (-step 1))]
  rw [hmass]
  exact phaseMassiveOperator_walkResolvent_apply D p hμ v

/-- Bundled two-sided inverse identities for the genuine augmented Green
resolvent. -/
theorem walkResolvent_twoSided
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    (walkResolvent D p μ).comp (phaseMassiveOperator D p μ) =
        ContinuousLinearMap.id ℂ _ ∧
      (phaseMassiveOperator D p μ).comp (walkResolvent D p μ) =
        ContinuousLinearMap.id ℂ _ := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact walkResolvent_phaseMassiveOperator_apply D p hμ v
  · apply ContinuousLinearMap.ext
    intro v
    exact phaseMassiveOperator_walkResolvent_apply D p hμ v

/-- Exact two-mass resolvent identity on the original augmented carrier.
The sign is `(ν - μ) R_μ R_ν`. -/
theorem walkResolvent_sub_resolvent
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (v : Lp ℂ p (law D)) :
    walkResolvent D p μ v - walkResolvent D p ν v =
      ((ν - μ : ℝ) : ℂ) • walkResolvent D p μ (walkResolvent D p ν v) := by
  have hleft := walkResolvent_phaseMassiveOperator_apply D p hμ
    (walkResolvent D p ν v)
  have hright := phaseMassiveOperator_walkResolvent_apply D p hν v
  have hoperators : phaseMassiveOperator D p μ =
      phaseMassiveOperator D p ν + ((μ - ν : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (Lp ℂ p (law D)) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [phaseMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    push_cast
    module
  rw [hoperators] at hleft
  simp only [add_apply, smul_apply, map_add, map_smul,
    ContinuousLinearMap.id_apply] at hleft
  rw [hright] at hleft
  have ha : walkResolvent D p μ v = walkResolvent D p ν v -
      (((μ - ν : ℝ) : ℂ) • walkResolvent D p μ (walkResolvent D p ν v)) :=
    eq_sub_of_add_eq hleft
  calc
    walkResolvent D p μ v - walkResolvent D p ν v =
        -(((μ - ν : ℝ) : ℂ) • walkResolvent D p μ (walkResolvent D p ν v)) := by
      rw [ha]
      abel
    _ = ((ν - μ : ℝ) : ℂ) • walkResolvent D p μ (walkResolvent D p ν v) := by
      rw [show ((ν - μ : ℝ) : ℂ) = -((μ - ν : ℝ) : ℂ) by push_cast; ring, neg_smul]

/-- Quantitative mass defect of the actual augmented Green resolvent. No
mass-independent upper envelope is asserted. -/
theorem norm_walkResolvent_sub_resolvent_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (v : Lp ℂ p (law D)) :
    ‖walkResolvent D p μ v - walkResolvent D p ν v‖ ≤
      |μ - ν| * μ⁻¹ * ν⁻¹ * ‖v‖ := by
  rw [walkResolvent_sub_resolvent D p hμ hν, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |ν - μ| * ‖walkResolvent D p μ (walkResolvent D p ν v)‖ ≤
        |ν - μ| * (μ⁻¹ * ‖walkResolvent D p ν v‖) :=
      mul_le_mul_of_nonneg_left (norm_walkResolvent_apply_le_inv hμ D p _)
        (abs_nonneg _)
    _ ≤ |ν - μ| * (μ⁻¹ * (ν⁻¹ * ‖v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (norm_walkResolvent_apply_le_inv hν D p v)
        (inv_nonneg.2 hμ.le)
    _ = |μ - ν| * μ⁻¹ * ν⁻¹ * ‖v‖ := by
      rw [abs_sub_comm]
      ring

/-- Continuous-operator form of the two-mass defect estimate. -/
theorem norm_walkResolvent_sub_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    ‖walkResolvent D p μ - walkResolvent D p ν‖ ≤
      |μ - ν| * μ⁻¹ * ν⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact norm_walkResolvent_sub_resolvent_le D p hμ hν v

/-- Exact mass defect of the first genuine stream corrector. -/
theorem streamCorrectorOne_sub_resolvent
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ψ : Lp ℂ p (law D)) :
    streamCorrectorOne D p μ ψ - streamCorrectorOne D p ν ψ =
      ((ν - μ : ℝ) : ℂ) • walkResolvent D p μ (streamCorrectorOne D p ν ψ) := by
  simpa only [streamCorrectorOne, ContinuousLinearMap.comp_apply] using
    walkResolvent_sub_resolvent D p hμ hν (phaseForcingOne D p ψ)

/-- First-corrector mass defect, retaining the explicit `ν⁻¹` Green factor
and the proved `ν⁻¹/²` scalar-corrector factor. -/
theorem norm_streamCorrectorOne_sub_resolvent_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorOne D p μ ψ - streamCorrectorOne D p ν ψ‖ ≤
      |μ - ν| * μ⁻¹ * ((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖ := by
  rw [streamCorrectorOne_sub_resolvent D p hμ hν, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |ν - μ| * ‖walkResolvent D p μ (streamCorrectorOne D p ν ψ)‖ ≤
        |ν - μ| * (μ⁻¹ * ‖streamCorrectorOne D p ν ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_walkResolvent_apply_le_inv hμ D p _)
        (abs_nonneg _)
    _ ≤ |ν - μ| * (μ⁻¹ *
        (((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (norm_streamCorrectorOne_le D p hν ψ)
        (inv_nonneg.2 hμ.le)
    _ = |μ - ν| * μ⁻¹ * ((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖ := by
      rw [abs_sub_comm]
      ring

/-- Exact mass defect of the second genuine stream corrector. -/
theorem streamCorrectorTwo_sub_resolvent
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ψ : Lp ℂ p (law D)) :
    streamCorrectorTwo D p μ ψ - streamCorrectorTwo D p ν ψ =
      ((ν - μ : ℝ) : ℂ) • walkResolvent D p μ (streamCorrectorTwo D p ν ψ) := by
  simpa only [streamCorrectorTwo, ContinuousLinearMap.comp_apply] using
    walkResolvent_sub_resolvent D p hμ hν (phaseForcingTwo D p ψ)

/-- Second-corrector mass defect with both mass scales explicit. -/
theorem norm_streamCorrectorTwo_sub_resolvent_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorTwo D p μ ψ - streamCorrectorTwo D p ν ψ‖ ≤
      |μ - ν| * μ⁻¹ * ((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖ := by
  rw [streamCorrectorTwo_sub_resolvent D p hμ hν, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |ν - μ| * ‖walkResolvent D p μ (streamCorrectorTwo D p ν ψ)‖ ≤
        |ν - μ| * (μ⁻¹ * ‖streamCorrectorTwo D p ν ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_walkResolvent_apply_le_inv hμ D p _)
        (abs_nonneg _)
    _ ≤ |ν - μ| * (μ⁻¹ *
        (((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (norm_streamCorrectorTwo_le D p hν ψ)
        (inv_nonneg.2 hμ.le)
    _ = |μ - ν| * μ⁻¹ * ((8 * Real.sqrt Real.pi) * (Real.sqrt ν)⁻¹) * ‖ψ‖ := by
      rw [abs_sub_comm]
      ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
