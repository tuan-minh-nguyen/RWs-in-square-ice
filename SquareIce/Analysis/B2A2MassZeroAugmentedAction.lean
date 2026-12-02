import SquareIce.Analysis.B2A2MassZeroRawL2
import SquareIce.InfiniteVolume.StreamGradientB1A1B2A2PhaseL2

set_option warningAsError true

/-!
# Mass-zero B2A2 coefficients and the actual four-face phase rows

The raw mass-zero Fourier multiplier and the older `periodicKernel2` integral
are identified without a continuity or summability assumption.  Measurability
and the bound by one suffice for Fubini on the fundamental square.  This gives
the literal reflected coefficient, displacement and sign dictionary for rows
one and three of `D u₂` at mass zero, together with their raw strong-`L²`
bounds.  Finite raw cutoffs are also written with the actual augmented
translations.  No untruncated phase-action limit is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroAugmentedAction

noncomputable section

open SquareIce InfiniteVolume MassiveMultiplier Transverse DiscreteMikhlin
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.MassiveMultiplier.StreamGradientAssembly

set_option maxHeartbeats 800000

/-- Fubini on the fundamental square with integrability, rather than
continuity, as its hypothesis. -/
lemma setIntegral_fundamentalSquare_eq_iterated_of_integrable
    {F : ℝ → ℝ → ℂ}
    (hF : Integrable (Function.uncurry F)
      (((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)))) :
    (∫ x : Fin 2 → ℝ in {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F (x 0) (x 1)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y := by
  let I : Set ℝ := Set.Ioc 0 1
  let μ : Measure ℝ := volume.restrict I
  have hs : {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => I) := by
    ext x
    simp [I]
  rw [hs]
  change (∫ x, F (x 0) (x 1)
      ∂((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin 2 => I)))) = _
  rw [Measure.restrict_pi_pi]
  have hp := measurePreserving_finTwoArrow μ
  have hmp := hp.integral_comp' (fun p : ℝ × ℝ => F p.1 p.2)
  have hregroup :
      (∫ x : Fin 2 → ℝ, F (x 0) (x 1) ∂Measure.pi (fun _ => μ)) =
        ∫ p : ℝ × ℝ, F p.1 p.2 ∂μ.prod μ := by
    simpa only [MeasurableEquiv.finTwoArrow_apply] using hmp
  change (∫ x : Fin 2 → ℝ, F (x 0) (x 1) ∂Measure.pi (fun _ => μ)) = _
  rw [hregroup]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact (MeasureTheory.integral_integral hF).symm

/-- The two Fourier normalizations agree for the discontinuous literal
mass-zero B2A2 symbol.  It is measurable and bounded by one, hence integrable
on the period square. -/
theorem periodicB2A2Kernel_zero_eq_periodicKernel2 (k : TwoIndex) :
    periodicB2A2Kernel 0 k = periodicKernel2 (periodicB2A2Coefficient 0) k := by
  let F : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (k 0) x * (periodicPhase (k 1) y * periodicB2A2Coefficient 0 x y)
  have hFm : Measurable (Function.uncurry F) := by
    exact (((continuous_periodicPhase (k 0)).comp continuous_fst).measurable.mul
      (((continuous_periodicPhase (k 1)).comp continuous_snd).measurable.mul
        measurable_periodicB2A2Coefficient_zero))
  have hFbound : ∀ p : ℝ × ℝ, ‖Function.uncurry F p‖ ≤ 1 := by
    intro p
    change ‖periodicPhase (k 0) p.1 *
      (periodicPhase (k 1) p.2 * periodicB2A2Coefficient 0 p.1 p.2)‖ ≤ 1
    rw [norm_mul, norm_periodicPhase, one_mul, norm_mul, norm_periodicPhase, one_mul]
    exact norm_periodicB2A2Coefficient_zero_le_one _ _
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hInt : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ⟨hFm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    exact Filter.Eventually.of_forall hFbound
  unfold periodicB2A2Kernel b2A2SymbolTorus
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ => (0 : ℝ))]
  simp only [zero_add]
  rw [periodicKernel2_eq_iterated]
  rw [← setIntegral_fundamentalSquare_eq_iterated_of_integrable hInt]
  have hs : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) by ext x; simp]
    rw [measurableSet_pi Set.countable_univ]
    exact Or.inl (fun _ _ => measurableSet_Ioc)
  symm
  apply setIntegral_congr_fun hs
  intro x hx
  have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 0
  have hx1 : x 1 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 1
  have hr0 : representative (fun i => (x i : UnitAddCircle)) 0 = x 0 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx0]
  have hr1 : representative (fun i => (x i : UnitAddCircle)) 1 = x 1 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx1]
  change periodicPhase (k 0) (x 0) *
    (periodicPhase (k 1) (x 1) * periodicB2A2Coefficient 0 (x 0) (x 1)) = _
  simp only [mFourier_neg_coe_finTwo, smul_eq_mul]
  rw [hr0, hr1]
  ring

/-- The old reflected lattice coefficient is the raw mass-zero Fourier
coefficient, including the coordinate reflection. -/
theorem reflectedB2A2_zero_eq_periodicB2A2Kernel_reindexed (z : Lattice) :
    reflectedB2A2 0 z = periodicB2A2Kernel 0 ((finTwoArrowEquiv ℤ).symm (-z)) := by
  change periodicKernel2 (periodicB2A2Coefficient 0)
    ((finTwoArrowEquiv ℤ).symm (-z)) = _
  exact (periodicB2A2Kernel_zero_eq_periodicKernel2 _).symm

/-- Literal B2A2 southwest row of `D u₂` at mass zero: negative `faceScale`
and diagonal displacement, with no positive-mass hypothesis. -/
theorem streamGradientKernelTwo_zero_one_reindex (n : TwoIndex) :
    streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel 0 (-(n - rawStepZeroOne)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB2A2 0)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_zero_eq_periodicB2A2Kernel_reindexed,
    neg_sub_stepZeroOne_reindex, Equiv.symm_apply_apply]

/-- Literal B2A2 north row of `D u₂` at mass zero: positive `faceScale` and
north displacement, with no positive-mass hypothesis. -/
theorem streamGradientKernelTwo_zero_three_reindex (n : TwoIndex) :
    streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel 0 (-(n - rawStepOneB2A2)) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 1) (reflectedB2A2 0)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_zero_eq_periodicB2A2Kernel_reindexed,
    neg_sub_stepOneB2A2_reindex, Equiv.symm_apply_apply]

/-- Raw strong `L²` estimate of the literal mass-zero southwest B2A2 row. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_zero_one :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    hasStrongType_two_kernelConvolution_periodicB2A2_zero
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
  have heq : (fun n : TwoIndex => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
        (periodicB2A2Kernel 0) := by
    funext n
    exact streamGradientKernelTwo_zero_one_reindex n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- Raw strong `L²` estimate of the literal mass-zero north B2A2 row. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_zero_three :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count
      ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
  have h := hasStrongType_two_scaledReflectedRawKernel
    hasStrongType_two_kernelConvolution_periodicB2A2_zero
    (SquareIce.Stream.faceScale : ℂ) rawStepOneB2A2
  have heq : (fun n : TwoIndex => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernel (SquareIce.Stream.faceScale : ℂ) rawStepOneB2A2
        (periodicB2A2Kernel 0) := by
    funext n
    exact streamGradientKernelTwo_zero_three_reindex n
  rw [heq]
  simpa only [mul_one, ← enorm_eq_nnnorm] using h

/-- The southwest raw constant is exactly the physical face scale. -/
theorem massZero_southwest_raw_constant :
    ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal SquareIce.Stream.faceScale := by
  rw [← enorm_eq_nnnorm, ← ofReal_norm, norm_neg, complex_norm_faceScale]

/-- The north raw constant is exactly the same physical face scale. -/
theorem massZero_north_raw_constant :
    ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal SquareIce.Stream.faceScale := by
  rw [← enorm_eq_nnnorm, ← ofReal_norm, complex_norm_faceScale]

/-- Raw mass-zero southwest B2A2 endpoint with `ofReal faceScale` as the
explicit physical normalization. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_zero_one_ofReal :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count (ENNReal.ofReal SquareIce.Stream.faceScale) := by
  rw [← massZero_southwest_raw_constant]
  exact hasStrongType_two_raw_streamGradientKernelTwo_zero_one

/-- Raw mass-zero north B2A2 endpoint with the same explicit normalization. -/
theorem hasStrongType_two_raw_streamGradientKernelTwo_zero_three_ofReal :
    HasStrongType (kernelConvolution (fun n : TwoIndex =>
      streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n))) 2 2
      Measure.count Measure.count (ENNReal.ofReal SquareIce.Stream.faceScale) := by
  rw [← massZero_north_raw_constant]
  exact hasStrongType_two_raw_streamGradientKernelTwo_zero_three

/-- A finite raw-index cutoff written directly in the actual augmented action.
The coefficient and translation use the same negative lattice displacement. -/
noncomputable def augmentedLatticeCutoff (D : StationaryModel)
    (KLat : Lattice → ℂ) (s : Finset TwoIndex) :
    Lp ℂ 2 (law D) →L[ℂ] Lp ℂ 2 (law D) :=
  ∑ z ∈ s, KLat (-twoIndexLattice z) •
    (translateLp D 2 (-twoIndexLattice z)).toContinuousLinearMap

/-- The generic raw cutoff and its literal augmented-translation form are
definitionally the same after the raw/lattice reindexing. -/
theorem phaseCutoff_eq_augmentedLatticeCutoff (D : StationaryModel)
    (KLat : Lattice → ℂ) (s : Finset TwoIndex) :
    phaseCutoff D (fun n => KLat (finTwoArrowEquiv ℤ n)) s =
      augmentedLatticeCutoff D KLat s := by
  unfold phaseCutoff augmentedLatticeCutoff reflectedPhaseTranslate rawReflect
  apply Finset.sum_congr rfl
  intro z hz
  have hneg : (-z : TwoIndex) = ![-z 0, -z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hneg]
  rfl

/-- Actual augmented-action representation of the mass-zero southwest B2A2
row on every finite raw cutoff. -/
theorem phaseCutoff_massZero_southwest_eq_augmented (D : StationaryModel)
    (s : Finset TwoIndex) :
    phaseCutoff D (fun n => streamGradientKernelTwo 0 1 (finTwoArrowEquiv ℤ n)) s =
      augmentedLatticeCutoff D (streamGradientKernelTwo 0 1) s :=
  phaseCutoff_eq_augmentedLatticeCutoff D _ _

/-- Actual augmented-action representation of the mass-zero north B2A2 row on
every finite raw cutoff. -/
theorem phaseCutoff_massZero_north_eq_augmented (D : StationaryModel)
    (s : Finset TwoIndex) :
    phaseCutoff D (fun n => streamGradientKernelTwo 0 3 (finTwoArrowEquiv ℤ n)) s =
      augmentedLatticeCutoff D (streamGradientKernelTwo 0 3) s :=
  phaseCutoff_eq_augmentedLatticeCutoff D _ _

end

end SquareIce.MassiveMultiplier.MassZeroAugmentedAction
