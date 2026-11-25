import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwo
import SquareIce.TorusLimit.FiniteExpectation

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# A period-six nonzero client and the cutoff-two norm obstruction

The uniform translation orbit of a six-column square-ice configuration gives
an actual stationary model.  Its vertical origin arrow has exact cutoff-two
phase-sector norm squares `6` and `2/3`.  Thus the cutoff-one compatibility
between canonical phase-sector norms does not survive at cutoff two.  The
column configuration is only an explicit finite model, not the full-plane
Gibbs law.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open SquareIce SquareIce.MassiveMultiplier SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.TorusLimit

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-- Horizontal arrows are all backward; vertical arrows are forward in the
first three columns and backward in the last three. -/
def sixColumnConfiguration : Configuration 6 where
  arrow x i := if i = 0 then .backward else
    (if x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 then .forward else .backward)

/-- Every column configuration satisfies the ice rule: the horizontal
contribution vanishes and the vertical arrows do not depend on the row. -/
theorem ice_sixColumnConfiguration : IceConfiguration sixColumnConfiguration := by
  intro x
  simp [IceAt, sixColumnConfiguration, Environment.Torus.step, Arrow.value]

/-- The explicit six-periodic square-ice environment. -/
def sixColumnEnvironment : IceEnvironment 6 :=
  ⟨sixColumnConfiguration, ice_sixColumnConfiguration⟩

/-- Its torus translate, lifted to the actual full-plane environment space. -/
def sixColumnSampleEnv (z : Vertex 6) : Environment :=
  periodicLift (z +ᵥ sixColumnEnvironment)

/-- The integer vertical-arrow value in a column. -/
def sixColumnValue (r : ZMod 6) : ℤ :=
  if r = 0 ∨ r = 1 ∨ r = 2 then 1 else -1

@[simp] theorem arrow_sixColumnSampleEnv (z : Vertex 6) (i : Axis) (x : Lattice) :
    arrow i (sixColumnSampleEnv z) x =
      if i = 0 then -1 else sixColumnValue ((vertexMod 6 x + z).1) := by
  simp only [sixColumnSampleEnv, periodicLift_arrow]
  rw [iceEnvironment_vadd_arrow]
  fin_cases i
  · simp [sixColumnEnvironment, sixColumnConfiguration, sixColumnValue, arrowIntValue]
  · simp [sixColumnEnvironment, sixColumnConfiguration, sixColumnValue, arrowIntValue]
    split_ifs <;> rfl

@[simp] theorem translate_sixColumnSampleEnv (w : Lattice) (z : Vertex 6) :
    translate w (sixColumnSampleEnv z) = sixColumnSampleEnv (vertexMod 6 w + z) := by
  simpa only [sixColumnSampleEnv, add_vadd] using
    (periodicLift_translate 6 (z +ᵥ sixColumnEnvironment) w).symm

/-- Uniform labels for the finite translation orbit. -/
noncomputable def sixColumnOrbitUniform : Measure (Vertex 6) :=
  (PMF.uniformOfFintype _).toMeasure

instance sixColumnOrbitUniform_isProbability : IsProbabilityMeasure sixColumnOrbitUniform := by
  unfold sixColumnOrbitUniform
  infer_instance

lemma measurable_sixColumnSampleEnv : Measurable sixColumnSampleEnv :=
  (measurable_periodicLift 6).comp Measurable.of_discrete

/-- Pushforward of the uniform label law to the actual environment space. -/
noncomputable def sixColumnOrbitMeasure : Measure Environment :=
  Measure.map sixColumnSampleEnv sixColumnOrbitUniform

instance sixColumnOrbitMeasure_isProbability : IsProbabilityMeasure sixColumnOrbitMeasure :=
  Measure.isProbabilityMeasure_map measurable_sixColumnSampleEnv.aemeasurable

lemma sixColumnOrbitMeasure_map_translate (w : Lattice) :
    Measure.map (SquareIce.translate w) sixColumnOrbitMeasure = sixColumnOrbitMeasure := by
  have hpoint (z : Vertex 6) :
      SquareIce.translate w (sixColumnSampleEnv z) = sixColumnSampleEnv (vertexMod 6 w + z) := by
    exact translate_sixColumnSampleEnv w z
  unfold sixColumnOrbitMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate w) measurable_sixColumnSampleEnv]
  simp only [Function.comp_def, hpoint]
  calc
    Measure.map (fun z => sixColumnSampleEnv (vertexMod 6 w + z)) sixColumnOrbitUniform =
        Measure.map sixColumnSampleEnv
          (Measure.map (fun z => vertexMod 6 w + z) sixColumnOrbitUniform) := by
      rw [Measure.map_map measurable_sixColumnSampleEnv Measurable.of_discrete]
      rfl
    Measure.map sixColumnSampleEnv
        (Measure.map (fun z => vertexMod 6 w + z) sixColumnOrbitUniform) =
        Measure.map sixColumnSampleEnv sixColumnOrbitUniform := by
      let e : Vertex 6 ≃ Vertex 6 :=
        { toFun := fun z => vertexMod 6 w + z
          invFun := fun z => -(vertexMod 6 w) + z
          left_inv := by intro z; dsimp; simp
          right_inv := by intro z; dsimp; simp }
      exact congrArg (Measure.map sixColumnSampleEnv) (uniformPmfMeasure_map_equiv e)

/-- The concrete stationary period-six model. -/
noncomputable def sixColumnModel : StationaryModel :=
  StationaryModel.mk sixColumnOrbitMeasure sixColumnOrbitMeasure_isProbability
    (fun w => ⟨InfiniteVolume.measurable_translate w, sixColumnOrbitMeasure_map_translate w⟩)

/-- The nonzero vertical origin arrow as a complex bounded observable. -/
def sixColumnOriginArrow (ω : Environment) : ℂ := (arrow 1 ω 0 : ℂ)

lemma measurable_sixColumnOriginArrow : Measurable sixColumnOriginArrow :=
  measurable_arrowComplex 1 0

lemma norm_sixColumnOriginArrow (ω : Environment) : ‖sixColumnOriginArrow ω‖ ≤ 1 :=
  (norm_arrowComplex 1 ω 0).le

/-- Its canonical representative in the period-six model's Hilbert space. -/
noncomputable def sixColumnOriginArrowL2 : sixColumnModel.H :=
  sixColumnModel.boundedLp 2 measurable_sixColumnOriginArrow 1 norm_sixColumnOriginArrow

lemma coeFn_sixColumnOriginArrowL2 :
    sixColumnOriginArrowL2 =ᵐ[sixColumnModel.π] sixColumnOriginArrow :=
  sixColumnModel.coeFn_boundedLp 2 measurable_sixColumnOriginArrow 1 norm_sixColumnOriginArrow

/-- A signed combination of the long and short base-space parts. -/
def sixColumnBaseCombination (s : ℂ) (v : sixColumnModel.H) : sixColumnModel.H :=
  cutoffTwoLong sixColumnModel v + s • cutoffTwoShort sixColumnModel v

/-- Its literal environment representative. -/
def sixColumnDirect (s : ℂ) (ω : Environment) : ℂ :=
  (2 : ℂ)⁻¹ * (sixColumnOriginArrow (translate ((2 : ℤ) • InfiniteVolume.step 0) ω) -
      sixColumnOriginArrow (translate (-((2 : ℤ) • InfiniteVolume.step 0)) ω)) +
    s * (sixColumnOriginArrow (translate (InfiniteVolume.step 0) ω) -
      sixColumnOriginArrow (translate (-InfiniteVolume.step 0) ω))

lemma measurable_sixColumnDirect (s : ℂ) : Measurable (sixColumnDirect s) := by
  apply Measurable.add
  · apply Measurable.mul measurable_const
    exact (measurable_sixColumnOriginArrow.comp
      (InfiniteVolume.measurable_translate ((2 : ℤ) • InfiniteVolume.step 0))).sub
      (measurable_sixColumnOriginArrow.comp
        (InfiniteVolume.measurable_translate (-((2 : ℤ) • InfiniteVolume.step 0))))
  · apply Measurable.mul measurable_const
    exact (measurable_sixColumnOriginArrow.comp
      (InfiniteVolume.measurable_translate (InfiniteVolume.step 0))).sub
      (measurable_sixColumnOriginArrow.comp
        (InfiniteVolume.measurable_translate (-InfiniteVolume.step 0)))

/-- The signed base combination has the expected literal representative. -/
lemma coeFn_sixColumnBaseCombination (s : ℂ) :
    sixColumnBaseCombination s sixColumnOriginArrowL2 =ᵐ[sixColumnModel.π]
      sixColumnDirect s := by
  filter_upwards [Lp.coeFn_add
      (cutoffTwoLong sixColumnModel sixColumnOriginArrowL2)
      (s • cutoffTwoShort sixColumnModel sixColumnOriginArrowL2),
    Lp.coeFn_smul s (cutoffTwoShort sixColumnModel sixColumnOriginArrowL2),
    Lp.coeFn_smul (2 : ℂ)⁻¹
      (sixColumnModel.translateL ((2 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2 -
        sixColumnModel.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) sixColumnOriginArrowL2),
    Lp.coeFn_sub
      (sixColumnModel.translateL ((2 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2)
      (sixColumnModel.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) sixColumnOriginArrowL2),
    Lp.coeFn_sub (sixColumnModel.translateL (InfiniteVolume.step 0) sixColumnOriginArrowL2)
      (sixColumnModel.translateL (-InfiniteVolume.step 0) sixColumnOriginArrowL2),
    sixColumnModel.coeFn_translateL ((2 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2,
    sixColumnModel.coeFn_translateL (-((2 : ℤ) • InfiniteVolume.step 0)) sixColumnOriginArrowL2,
    sixColumnModel.coeFn_translateL (InfiniteVolume.step 0) sixColumnOriginArrowL2,
    sixColumnModel.coeFn_translateL (-InfiniteVolume.step 0) sixColumnOriginArrowL2,
    sixColumnModel.ae_translate ((2 : ℤ) • InfiniteVolume.step 0) coeFn_sixColumnOriginArrowL2,
    sixColumnModel.ae_translate (-((2 : ℤ) • InfiniteVolume.step 0)) coeFn_sixColumnOriginArrowL2,
    sixColumnModel.ae_translate (InfiniteVolume.step 0) coeFn_sixColumnOriginArrowL2,
    sixColumnModel.ae_translate (-InfiniteVolume.step 0) coeFn_sixColumnOriginArrowL2]
    with ω hadd hs hlong hsubtwo hsubone hp2 hm2 hp1 hm1 hvp2 hvm2 hvp1 hvm1
  change (cutoffTwoLong sixColumnModel sixColumnOriginArrowL2 +
    s • cutoffTwoShort sixColumnModel sixColumnOriginArrowL2) ω = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (((2 : ℂ)⁻¹ •
    (sixColumnModel.translateL ((2 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2 -
      sixColumnModel.translateL (-((2 : ℤ) • InfiniteVolume.step 0)) sixColumnOriginArrowL2)) ω) +
      s * (cutoffTwoShort sixColumnModel sixColumnOriginArrowL2) ω = _
  rw [hlong]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (2 : ℂ)⁻¹ *
      (sixColumnModel.translateL ((2 : ℤ) • InfiniteVolume.step 0) sixColumnOriginArrowL2 -
        sixColumnModel.translateL (-((2 : ℤ) • InfiniteVolume.step 0))
          sixColumnOriginArrowL2) ω +
      s * (sixColumnModel.translateL (InfiniteVolume.step 0) sixColumnOriginArrowL2 -
        sixColumnModel.translateL (-InfiniteVolume.step 0) sixColumnOriginArrowL2) ω = _
  rw [hsubtwo, hsubone]
  simp only [Pi.sub_apply]
  rw [hp2, hm2, hp1, hm1, hvp2, hvm2, hvp1, hvm1]
  rfl

@[simp] lemma sixColumnBaseCombination_one :
    sixColumnBaseCombination 1 sixColumnOriginArrowL2 =
      cutoffTwoLong sixColumnModel sixColumnOriginArrowL2 +
        cutoffTwoShort sixColumnModel sixColumnOriginArrowL2 := by
  simp [sixColumnBaseCombination]

@[simp] lemma sixColumnBaseCombination_neg_one :
    sixColumnBaseCombination (-1) sixColumnOriginArrowL2 =
      cutoffTwoLong sixColumnModel sixColumnOriginArrowL2 -
        cutoffTwoShort sixColumnModel sixColumnOriginArrowL2 := by
  simp [sixColumnBaseCombination, sub_eq_add_neg]

private lemma norm_sq_eq_integral {μ : Measure Environment} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [pow_two]

/-- Transport the squared Hilbert norm to the finite orbit labels. -/
lemma norm_sq_sixColumnBaseCombination (s : ℂ) :
    ‖sixColumnBaseCombination s sixColumnOriginArrowL2‖ ^ 2 =
      ∫ z, ‖sixColumnDirect s (sixColumnSampleEnv z)‖ ^ 2 ∂sixColumnOrbitUniform := by
  rw [norm_sq_eq_integral]
  calc
    (∫ ω, ‖(sixColumnBaseCombination s sixColumnOriginArrowL2) ω‖ ^ 2
        ∂sixColumnModel.π) =
        ∫ ω, ‖sixColumnDirect s ω‖ ^ 2 ∂sixColumnModel.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_sixColumnBaseCombination s] with ω hω
      rw [hω]
    _ = ∫ z, ‖sixColumnDirect s (sixColumnSampleEnv z)‖ ^ 2
        ∂sixColumnOrbitUniform := by
      change (∫ ω, ‖sixColumnDirect s ω‖ ^ 2 ∂sixColumnOrbitMeasure) = _
      rw [sixColumnOrbitMeasure, integral_map measurable_sixColumnSampleEnv.aemeasurable
        (((measurable_sixColumnDirect s).norm.pow_const 2).aestronglyMeasurable)]

/-- The two-step integer difference at an orbit label. -/
def sixColumnLongDifference (z : Vertex 6) : ℤ :=
  sixColumnValue (z.1 + 2) - sixColumnValue (z.1 - 2)

/-- The one-step integer difference at an orbit label. -/
def sixColumnShortDifference (z : Vertex 6) : ℤ :=
  sixColumnValue (z.1 + 1) - sixColumnValue (z.1 - 1)

/-- The doubled even-sector expression, before the outer factor `1/2`. -/
def sixColumnEvenDoubled (z : Vertex 6) : ℤ :=
  sixColumnLongDifference z + 2 * sixColumnShortDifference z

/-- The doubled odd-sector expression, before the outer factor `1/2`. -/
def sixColumnOddDoubled (z : Vertex 6) : ℤ :=
  sixColumnLongDifference z - 2 * sixColumnShortDifference z

@[simp] lemma sixColumnDirect_sample (s : ℂ) (z : Vertex 6) :
    sixColumnDirect s (sixColumnSampleEnv z) =
      (2 : ℂ)⁻¹ * (sixColumnLongDifference z : ℂ) +
        s * (sixColumnShortDifference z : ℂ) := by
  simp [sixColumnDirect, sixColumnOriginArrow, sixColumnLongDifference,
    sixColumnShortDifference, vertexMod, InfiniteVolume.step]
  ring

@[simp] lemma sixColumnDirect_one_sample (z : Vertex 6) :
    sixColumnDirect 1 (sixColumnSampleEnv z) = (sixColumnEvenDoubled z : ℂ) / 2 := by
  rw [sixColumnDirect_sample]
  simp only [one_mul]
  unfold sixColumnEvenDoubled
  push_cast
  ring

@[simp] lemma sixColumnDirect_neg_one_sample (z : Vertex 6) :
    sixColumnDirect (-1) (sixColumnSampleEnv z) = (sixColumnOddDoubled z : ℂ) / 2 := by
  rw [sixColumnDirect_sample]
  simp only [neg_one_mul]
  unfold sixColumnOddDoubled
  push_cast
  ring

@[simp] lemma norm_sq_sixColumnDirect_one_sample (z : Vertex 6) :
    ‖sixColumnDirect 1 (sixColumnSampleEnv z)‖ ^ 2 =
      (sixColumnEvenDoubled z : ℝ) ^ 2 / 4 := by
  rw [sixColumnDirect_one_sample, norm_div, norm_intCast]
  norm_num [div_pow, sq_abs]

@[simp] lemma norm_sq_sixColumnDirect_neg_one_sample (z : Vertex 6) :
    ‖sixColumnDirect (-1) (sixColumnSampleEnv z)‖ ^ 2 =
      (sixColumnOddDoubled z : ℝ) ^ 2 / 4 := by
  rw [sixColumnDirect_neg_one_sample, norm_div, norm_intCast]
  norm_num [div_pow, sq_abs]

private lemma sum_sixColumnEvenDoubled_sq :
    (∑ z : Vertex 6, (sixColumnEvenDoubled z) ^ 2) = 864 := by
  decide +kernel

private lemma sum_sixColumnOddDoubled_sq :
    (∑ z : Vertex 6, (sixColumnOddDoubled z) ^ 2) = 96 := by
  decide +kernel

/-- Exact even-sector base norm square: `864/(36*4)=6`. -/
theorem norm_sq_sixColumnBaseCombination_one :
    ‖sixColumnBaseCombination 1 sixColumnOriginArrowL2‖ ^ 2 = 6 := by
  rw [norm_sq_sixColumnBaseCombination]
  unfold sixColumnOrbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_sixColumnDirect_one_sample]
  have hdiv : (∑ z : Vertex 6, (sixColumnEvenDoubled z : ℝ) ^ 2 / 4) =
      (∑ z : Vertex 6, (sixColumnEvenDoubled z : ℝ) ^ 2) / 4 := by
    exact (Finset.sum_div Finset.univ (fun z : Vertex 6 =>
      (sixColumnEvenDoubled z : ℝ) ^ 2) 4).symm
  have hsum : (∑ z : Vertex 6, (sixColumnEvenDoubled z : ℝ) ^ 2) = 864 := by
    exact_mod_cast sum_sixColumnEvenDoubled_sq
  rw [hdiv, hsum]
  norm_num

/-- Exact odd-sector base norm square: `96/(36*4)=2/3`. -/
theorem norm_sq_sixColumnBaseCombination_neg_one :
    ‖sixColumnBaseCombination (-1) sixColumnOriginArrowL2‖ ^ 2 = 2 / 3 := by
  rw [norm_sq_sixColumnBaseCombination]
  unfold sixColumnOrbitUniform
  rw [integral_uniformPmfMeasure]
  simp_rw [norm_sq_sixColumnDirect_neg_one_sample]
  have hdiv : (∑ z : Vertex 6, (sixColumnOddDoubled z : ℝ) ^ 2 / 4) =
      (∑ z : Vertex 6, (sixColumnOddDoubled z : ℝ) ^ 2) / 4 := by
    exact (Finset.sum_div Finset.univ (fun z : Vertex 6 =>
      (sixColumnOddDoubled z : ℝ) ^ 2) 4).symm
  have hsum : (∑ z : Vertex 6, (sixColumnOddDoubled z : ℝ) ^ 2) = 96 := by
    exact_mod_cast sum_sixColumnOddDoubled_sq
  rw [hdiv, hsum]
  norm_num

/-- The actual cutoff-two even phase-sector image has norm square six. -/
theorem phase_cutoffTwo_even_sixColumnOriginArrow_norm_sq :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ ^ 2 = 6 := by
  rw [phaseSeries_truncatedSheetKernel_two_evenLift, norm_evenLift,
    ← sixColumnBaseCombination_one]
  exact norm_sq_sixColumnBaseCombination_one

/-- The actual cutoff-two odd phase-sector image has norm square two thirds. -/
theorem phase_cutoffTwo_odd_sixColumnOriginArrow_norm_sq :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (oddLift sixColumnModel sixColumnOriginArrowL2)‖ ^ 2 = 2 / 3 := by
  rw [phaseSeries_truncatedSheetKernel_two_oddLift, (oddLift sixColumnModel).norm_map,
    ← sixColumnBaseCombination_neg_one]
  exact norm_sq_sixColumnBaseCombination_neg_one

/-- The two nonzero cutoff-two phase-sector norms are strictly separated. -/
theorem phase_cutoffTwo_sixColumnOriginArrow_norm_lt :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (oddLift sixColumnModel sixColumnOriginArrowL2)‖ <
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ := by
  have ho := norm_sq_sixColumnBaseCombination_neg_one
  have he := norm_sq_sixColumnBaseCombination_one
  rw [sixColumnBaseCombination_neg_one] at ho
  rw [sixColumnBaseCombination_one] at he
  have hnodd : 0 ≤ ‖cutoffTwoLong sixColumnModel sixColumnOriginArrowL2 -
      cutoffTwoShort sixColumnModel sixColumnOriginArrowL2‖ := norm_nonneg _
  have hneven : 0 ≤ ‖cutoffTwoLong sixColumnModel sixColumnOriginArrowL2 +
      cutoffTwoShort sixColumnModel sixColumnOriginArrowL2‖ := norm_nonneg _
  rw [phaseSeries_truncatedSheetKernel_two_evenLift,
    phaseSeries_truncatedSheetKernel_two_oddLift,
    (oddLift sixColumnModel).norm_map, norm_evenLift]
  nlinarith

/-- The cutoff-one universal phase-sector norm compatibility does not persist
as a universal statement at cutoff two. -/
theorem cutoffOne_sector_norm_compatibility_fails_at_cutoffTwo :
    ¬ (∀ (D : StationaryModel) (v : D.H),
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ =
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖) := by
  intro h
  have hlt := phase_cutoffTwo_sixColumnOriginArrow_norm_lt
  have heq := h sixColumnModel sixColumnOriginArrowL2
  rw [heq] at hlt
  exact (lt_irrefl _ hlt)

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo.Client
