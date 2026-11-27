import SquareIce.InfiniteVolume.NewB1A1WeakOneTransference
import SquareIce.Analysis.StreamGradientB2A1VectorLp

/-!
# Full four-face weak-`(1,1)` endpoint for the massive first correctors

The B1A2 raw weak endpoint and its coordinate swap supply the four phase rows
missing after the B1A1/B2A2 packages.  A threshold-four finite-union argument
assembles all eight literal rows into full `PiLp 1` weak estimates.  Separate
AE dictionary theorems identify these vector series with representatives of
`phaseFaceMapLp` applied to the genuine massive stream correctors at `p = 1`.
No interpolation, mass-zero limit, strong `L¹` estimate or QIP conclusion is
asserted.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.FullVectorWeakOneOne

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
open SquareIce.InfiniteVolume.PhaseAugmented.WeakOneTransference
open SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly

noncomputable section

def faceVector (F : Fin 4 → ℂ) : PiLp 1 (fun _ : Fin 4 => ℂ) :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 4 => ℂ)).symm F

@[simp] lemma faceVector_apply (F : Fin 4 → ℂ) (k : Fin 4) :
    faceVector F k = F k := rfl

private lemma enorm_faceVector_le_sum (v : PiLp 1 (fun _ : Fin 4 => ℂ)) :
    ‖v‖ₑ ≤ ∑ k, ‖v k‖ₑ := by
  simp only [enorm_eq_nnnorm]
  exact_mod_cast (PiLp.norm_eq_of_L1 v).le

private lemma distribution_faceVector_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → PiLp 1 (fun _ : Fin 4 => ℂ)) (t : ℝ≥0∞) :
    distribution v (4 * t) μ ≤ ∑ k, distribution (fun x => v x k) t μ := by
  unfold distribution
  calc
    μ {x | 4 * t < ‖v x‖ₑ} ≤ μ (⋃ k, {x | t < ‖v x k‖ₑ}) := by
      apply measure_mono
      intro x hx
      have hex : ∃ k, t < ‖v x k‖ₑ := by
        by_contra h
        push Not at h
        have hsum : (∑ k, ‖v x k‖ₑ) ≤ 4 * t := by
          calc
            (∑ k, ‖v x k‖ₑ) ≤ ∑ _k : Fin 4, t := Finset.sum_le_sum fun k _ => h k
            _ = 4 * t := by simp [Finset.sum_const, nsmul_eq_mul]
        have hv := (enorm_faceVector_le_sum (v x)).trans hsum
        exact (not_lt_of_ge hv) hx
      obtain ⟨k, hk⟩ := hex
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    _ ≤ ∑ k, μ {x | t < ‖v x k‖ₑ} := measure_iUnion_fintype_le μ _

private lemma wnorm_faceVector_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Ω → PiLp 1 (fun _ : Fin 4 => ℂ)) :
    wnorm v 1 μ ≤ 4 * ∑ k, wnorm (fun x => v x k) 1 μ := by
  rw [wnorm_ne_top (by simp)]
  simp only [ENNReal.toReal_one, wnorm', inv_one, ENNReal.rpow_one]
  refine iSup_le fun q => ?_
  let r : ℝ≥0 := q / 4
  have hr : (4 : ℝ≥0∞) * (r : ℝ≥0∞) = (q : ℝ≥0∞) := by
    dsimp [r]
    rw [ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hd := distribution_faceVector_le μ v (r : ℝ≥0∞)
  rw [hr] at hd
  calc
    (q : ℝ≥0∞) * distribution v (q : ℝ≥0∞) μ =
        4 * ((r : ℝ≥0∞) * distribution v (q : ℝ≥0∞) μ) := by
      rw [← hr]
      ring
    _ ≤ 4 * ((r : ℝ≥0∞) * ∑ k, distribution (fun x => v x k) (r : ℝ≥0∞) μ) := by
      gcongr
    _ = 4 * ∑ k, (r : ℝ≥0∞) * distribution (fun x => v x k) (r : ℝ≥0∞) μ := by
      rw [Finset.mul_sum]
    _ ≤ 4 * ∑ k, wnorm (fun x => v x k) 1 μ := by
      gcongr with k
      exact SquareIce.Transference.Weak.coe_mul_distribution_le_wnorm_one _ r

/-- Weak-(1,1) assembly in the exact `PiLp 1` fibre. -/ theorem
    hasWeakType_faceVector_of_rows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Fin 4 → (Ω → ℂ) → Ω → ℂ) (C : Fin 4 → ℝ≥0∞)
    (hT : ∀ k, HasWeakType (T k) 1 1 μ μ (C k)) :
    HasWeakType (fun f x => faceVector (fun k => T k f x)) 1 1 μ μ
      (4 * ∑ k, C k) := by
  intro f hf
  have hm : AEStronglyMeasurable (fun x => faceVector (fun k => T k f x)) μ := by
    apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 4 => ℂ)).symm.continuous.comp_aestronglyMeasurable
    exact (aemeasurable_pi_lambda _ fun k => (hT k f hf).1.aemeasurable).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  calc
    wnorm (fun x => faceVector (fun k => T k f x)) 1 μ ≤
        4 * ∑ k, wnorm (T k f) 1 μ := wnorm_faceVector_le μ _
    _ ≤ 4 * ∑ k, C k * eLpNorm f 1 μ := by
      gcongr with k
      exact (hT k f hf).2
    _ = 4 * ((∑ k, C k) * eLpNorm f 1 μ) := by rw [Finset.sum_mul]
    _ = (4 * ∑ k, C k) * eLpNorm f 1 μ := by ring

/-- Coordinate exchange transports the raw weak B1A2 endpoint to B2A1. -/ theorem
    hasWeakType_one_one_periodicB2A1_of_b1A2_weak {μ : ℝ} (hμ : 0 < μ)
    {C : ℝ≥0∞}
    (hweak : HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (periodicB2A1Kernel μ)) 1 1
      Measure.count Measure.count C := by
  intro f hf
  have h := hweak (f ∘ twoIndexSwap) (memLp_comp_twoIndexSwap hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hconv : kernelConvolution (periodicB2A1Kernel μ) f =
      fun n => -kernelConvolution (massiveB1A2Kernel μ)
        (f ∘ twoIndexSwap) (twoIndexSwap n) := by
    funext n
    exact kernelConvolution_periodicB2A1_eq_neg_swap hμ f n
  rw [hconv, wnorm_one_neg_comp_twoIndexSwap]
  calc
    wnorm (kernelConvolution (massiveB1A2Kernel μ) (f ∘ twoIndexSwap))
        1 Measure.count ≤ C * eLpNorm (f ∘ twoIndexSwap) 1 Measure.count := h.2
    _ = C * eLpNorm f 1 Measure.count := by rw [eLpNorm_comp_twoIndexSwap]

/-- The raw B2A1 weak endpoint at the established B1A2 constant. -/ theorem
    hasWeakType_one_one_periodicB2A1_actual {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicB2A1Kernel μ)) 1 1
      Measure.count Measure.count b1A2RawWeakConstant := by
  simpa only [coe_b1A2RawWeakConstantNN] using
    hasWeakType_one_one_periodicB2A1_of_b1A2_weak hμ
      (hasWeakType_one_one_massiveB1A2_actual_rawNN hμ)

/-- Phase-row constant attached to the B1A1/B2A2 raw endpoint. -/
noncomputable def b1A1PhaseWeakConstant (A : ℂ) : ℝ≥0∞ :=
  2 * (‖A‖ₑ * (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)))

/-- Phase-row constant attached to the B1A2/B2A1 raw endpoint. -/
noncomputable def b1A2PhaseWeakConstant (A : ℂ) : ℝ≥0∞ :=
  2 * (‖A‖ₑ * b1A2RawWeakConstant)

/-- Missing B2A1 diagonal row of the first genuine corrector. -/ theorem
    hasWeakType_streamGradientKernelOne_one_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelOne μ 1 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (b1A2PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 1) b1A2RawWeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A1_actual hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelOne_one_reindex hμ)

/-- Missing B2A1 north row of the first genuine corrector. -/ theorem
    hasWeakType_streamGradientKernelOne_three_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelOne μ 3 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (b1A2PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ)) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelOne hμ 3) b1A2RawWeakConstant_ne_top
    (hasWeakType_one_one_periodicB2A1_actual hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepOne
    (streamGradientKernelOne_three_reindex hμ)

/-- Missing B1A2 east row of the second genuine corrector. -/ theorem
    hasWeakType_streamGradientKernelTwo_zero_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelTwo μ 0 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (b1A2PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ))) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 0) b1A2RawWeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A2_actual hμ)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelTwo_zero_reindex hμ)

/-- Missing B1A2 diagonal row of the second genuine corrector. -/ theorem
    hasWeakType_streamGradientKernelTwo_two_weak_one
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelTwo μ 2 z *
      f (augTranslate z x)) 1 1 (law D) (law D)
      (b1A2PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ)) :=
  hasWeakType_phaseRow_of_scaledReflectedRaw D
    (summable_streamGradientKernelTwo hμ 2) b1A2RawWeakConstant_ne_top
    (hasWeakType_one_one_massiveB1A2_actual hμ)
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelTwo_two_reindex hμ)

/-- The genuine four-face kernel vector used by the first massive corrector. -/
def correctorOneWeakVector (μ : ℝ) (f : Ω → ℂ) (x : Ω) :
    PiLp 1 (fun _ : Fin 4 => ℂ) :=
  faceVector (fun k => ∑' z : Lattice, streamGradientKernelOne μ k z *
    f (augTranslate z x))

/-- The genuine four-face kernel vector used by the second massive corrector. -/
def correctorTwoWeakVector (μ : ℝ) (f : Ω → ℂ) (x : Ω) :
    PiLp 1 (fun _ : Fin 4 => ℂ) :=
  faceVector (fun k => ∑' z : Lattice, streamGradientKernelTwo μ k z *
    f (augTranslate z x))

/-- Row constants for `D u₁`: B1A1, B2A1, B1A1, B2A1. -/
noncomputable def correctorOneWeakRowConstant : Fin 4 → ℝ≥0∞ :=
  ![b1A1PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ)),
    b1A2PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ)),
    b1A1PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ),
    b1A2PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ)]

/-- Row constants for `D u₂`: B1A2, B2A2, B1A2, B2A2. -/
noncomputable def correctorTwoWeakRowConstant : Fin 4 → ℝ≥0∞ :=
  ![b1A2PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ)),
    b1A1PhaseWeakConstant (-(SquareIce.Stream.faceScale : ℂ)),
    b1A2PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ),
    b1A1PhaseWeakConstant (SquareIce.Stream.faceScale : ℂ)]

/-- Every first-corrector row has its literal weak endpoint constant. -/ theorem
    hasWeakType_correctorOne_rows (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin 4) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelOne μ k z *
      f (augTranslate z x)) 1 1 (law D) (law D) (correctorOneWeakRowConstant k) := by
  fin_cases k
  · exact hasWeakType_streamGradientKernelOne_zero_weak_one D hμ
  · exact hasWeakType_streamGradientKernelOne_one_weak_one D hμ
  · exact hasWeakType_streamGradientKernelOne_two_weak_one D hμ
  · exact hasWeakType_streamGradientKernelOne_three_weak_one D hμ

/-- Every second-corrector row has its literal weak endpoint constant. -/ theorem
    hasWeakType_correctorTwo_rows (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin 4) :
    HasWeakType (fun f x => ∑' z : Lattice, streamGradientKernelTwo μ k z *
      f (augTranslate z x)) 1 1 (law D) (law D) (correctorTwoWeakRowConstant k) := by
  fin_cases k
  · exact hasWeakType_streamGradientKernelTwo_zero_weak_one D hμ
  · exact hasWeakType_streamGradientKernelTwo_one_weak_one D hμ
  · exact hasWeakType_streamGradientKernelTwo_two_weak_one D hμ
  · exact hasWeakType_streamGradientKernelTwo_three_weak_one D hμ

/-- **Full four-face weak-`(1,1)` estimate for `D u₁`**, mass-uniform and with
all raw channel constants and translations retained. -/ theorem
    hasWeakType_correctorOne_vector (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (correctorOneWeakVector μ) 1 1 (law D) (law D)
      (4 * ∑ k, correctorOneWeakRowConstant k) :=
  hasWeakType_faceVector_of_rows _ _ (hasWeakType_correctorOne_rows D hμ)

/-- **Full four-face weak-`(1,1)` estimate for `D u₂`**, with the same
mass-independent four-union loss and no surrogate fibre norm. -/ theorem
    hasWeakType_correctorTwo_vector (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (correctorTwoWeakVector μ) 1 1 (law D) (law D)
      (4 * ∑ k, correctorTwoWeakRowConstant k) :=
  hasWeakType_faceVector_of_rows _ _ (hasWeakType_correctorTwo_rows D hμ)

lemma b1A1PhaseWeakConstant_ne_top (A : ℂ) : b1A1PhaseWeakConstant A ≠ ∞ := by
  unfold b1A1PhaseWeakConstant
  finiteness [massiveB1A1WeakConstant_ne_top]

lemma b1A2PhaseWeakConstant_ne_top (A : ℂ) : b1A2PhaseWeakConstant A ≠ ∞ := by
  unfold b1A2PhaseWeakConstant
  finiteness [b1A2RawWeakConstant_ne_top]

/-- The full first-vector constant is finite, so the endpoint is nontrivial. -/
theorem correctorOneWeakVectorConstant_ne_top :
    4 * ∑ k, correctorOneWeakRowConstant k ≠ ∞ := by
  simp only [correctorOneWeakRowConstant, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
      b1A1PhaseWeakConstant_ne_top _, b1A2PhaseWeakConstant_ne_top _⟩,
      b1A1PhaseWeakConstant_ne_top _⟩, b1A2PhaseWeakConstant_ne_top _⟩)

/-- The full second-vector constant is finite as well. -/
theorem correctorTwoWeakVectorConstant_ne_top :
    4 * ∑ k, correctorTwoWeakRowConstant k ≠ ∞ := by
  simp only [correctorTwoWeakRowConstant, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
      b1A2PhaseWeakConstant_ne_top _, b1A1PhaseWeakConstant_ne_top _⟩,
      b1A2PhaseWeakConstant_ne_top _⟩, b1A1PhaseWeakConstant_ne_top _⟩)

/-- A pointwise representative of the actual `PiLp 1` output of `D u₁`. -/
def actualCorrectorOneVectorRep (D : StationaryModel) (μ : ℝ)
    (v : Lp ℂ 1 (law D)) (x : Ω) : PiLp 1 (fun _ : Fin 4 => ℂ) :=
  faceVector (fun k => (phaseFaceMapLp D 1 (streamCorrectorOne D 1 μ v) k) x)

/-- A pointwise representative of the actual `PiLp 1` output of `D u₂`. -/
def actualCorrectorTwoVectorRep (D : StationaryModel) (μ : ℝ)
    (v : Lp ℂ 1 (law D)) (x : Ω) : PiLp 1 (fun _ : Fin 4 => ℂ) :=
  faceVector (fun k => (phaseFaceMapLp D 1 (streamCorrectorTwo D 1 μ v) k) x)

/-- AE identification of the first full vector series with the genuine
massive-corrector map, including replacement of an arbitrary `L¹` representative
by its `Lp` equivalence class. -/ theorem
    correctorOneWeakVector_ae_eq_actual (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    correctorOneWeakVector μ f =ᵐ[law D]
      actualCorrectorOneVectorRep D μ (hf.toLp f) := by
  let v := hf.toLp f
  have htrans (z : Lattice) : (fun x => v (augTranslate z x)) =ᵐ[law D]
      (fun x => f (augTranslate z x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  have hrow (k : Fin 4) : (fun x => ∑' z : Lattice, streamGradientKernelOne μ k z *
      f (augTranslate z x)) =ᵐ[law D]
      (fun x => (phaseFaceMapLp D 1 (streamCorrectorOne D 1 μ v) k) x) := by
    have hc : (phaseFaceMapLp D 1 (streamCorrectorOne D 1 μ v) k : Ω → ℂ) =ᵐ[law D]
        fun x => ∑' z : Lattice, streamGradientKernelOne μ k z *
          v (augTranslate z x) := by
      change (phaseComponentLp D 1 k (streamCorrectorOne D 1 μ v) : Ω → ℂ) =ᵐ[law D] _
      rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D 1 hμ]
      exact coeFn_convolutionOperator D 1 (summable_streamGradientKernelOne hμ k) v
    filter_upwards [hc, ae_all_iff.mpr htrans] with x hx ht
    calc
      (∑' z : Lattice, streamGradientKernelOne μ k z * f (augTranslate z x)) =
          ∑' z : Lattice, streamGradientKernelOne μ k z * v (augTranslate z x) :=
        tsum_congr fun z => by rw [ht z]
      _ = (phaseFaceMapLp D 1 (streamCorrectorOne D 1 μ v) k) x := hx.symm
  filter_upwards [ae_all_iff.mpr hrow] with x hx
  exact congrArg faceVector (funext hx)

/-- AE identification of the second full vector series with its genuine
massive-corrector map. -/ theorem
    correctorTwoWeakVector_ae_eq_actual (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    correctorTwoWeakVector μ f =ᵐ[law D]
      actualCorrectorTwoVectorRep D μ (hf.toLp f) := by
  let v := hf.toLp f
  have htrans (z : Lattice) : (fun x => v (augTranslate z x)) =ᵐ[law D]
      (fun x => f (augTranslate z x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  have hrow (k : Fin 4) : (fun x => ∑' z : Lattice, streamGradientKernelTwo μ k z *
      f (augTranslate z x)) =ᵐ[law D]
      (fun x => (phaseFaceMapLp D 1 (streamCorrectorTwo D 1 μ v) k) x) := by
    have hc : (phaseFaceMapLp D 1 (streamCorrectorTwo D 1 μ v) k : Ω → ℂ) =ᵐ[law D]
        fun x => ∑' z : Lattice, streamGradientKernelTwo μ k z *
          v (augTranslate z x) := by
      change (phaseComponentLp D 1 k (streamCorrectorTwo D 1 μ v) : Ω → ℂ) =ᵐ[law D] _
      rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D 1 hμ]
      exact coeFn_convolutionOperator D 1 (summable_streamGradientKernelTwo hμ k) v
    filter_upwards [hc, ae_all_iff.mpr htrans] with x hx ht
    calc
      (∑' z : Lattice, streamGradientKernelTwo μ k z * f (augTranslate z x)) =
          ∑' z : Lattice, streamGradientKernelTwo μ k z * v (augTranslate z x) :=
        tsum_congr fun z => by rw [ht z]
      _ = (phaseFaceMapLp D 1 (streamCorrectorTwo D 1 μ v) k) x := hx.symm
  filter_upwards [ae_all_iff.mpr hrow] with x hx
  exact congrArg faceVector (funext hx)

/-- Weak endpoint for a pointwise representative of the actual first-corrector
`PiLp 1` output, rather than only for its kernel syntax. -/ theorem
    wnorm_actualCorrectorOneVectorRep_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (actualCorrectorOneVectorRep D μ (hf.toLp f)) 1 (law D) ≤
      (4 * ∑ k, correctorOneWeakRowConstant k) * eLpNorm f 1 (law D) := by
  calc
    wnorm (actualCorrectorOneVectorRep D μ (hf.toLp f)) 1 (law D) =
        wnorm (correctorOneWeakVector μ f) 1 (law D) :=
      (SquareIce.Transference.Weak.wnorm_congr_ae 1
        (correctorOneWeakVector_ae_eq_actual D hμ hf)).symm
    _ ≤ _ := (hasWeakType_correctorOne_vector D hμ f hf).2

/-- Weak endpoint for a pointwise representative of the actual second-corrector
`PiLp 1` output. -/ theorem
    wnorm_actualCorrectorTwoVectorRep_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    {f : Ω → ℂ} (hf : MemLp f 1 (law D)) :
    wnorm (actualCorrectorTwoVectorRep D μ (hf.toLp f)) 1 (law D) ≤
      (4 * ∑ k, correctorTwoWeakRowConstant k) * eLpNorm f 1 (law D) := by
  calc
    wnorm (actualCorrectorTwoVectorRep D μ (hf.toLp f)) 1 (law D) =
        wnorm (correctorTwoWeakVector μ f) 1 (law D) :=
      (SquareIce.Transference.Weak.wnorm_congr_ae 1
        (correctorTwoWeakVector_ae_eq_actual D hμ hf)).symm
    _ ≤ _ := (hasWeakType_correctorTwo_vector D hμ f hf).2

set_option pp.fullNames true in
#print axioms enorm_faceVector_le_sum
set_option pp.fullNames true in
#print axioms distribution_faceVector_le
set_option pp.fullNames true in
#print axioms wnorm_faceVector_le

end
end SquareIce.InfiniteVolume.PhaseAugmented.FullVectorWeakOneOne
