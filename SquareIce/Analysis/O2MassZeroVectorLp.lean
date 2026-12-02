import SquareIce.Analysis.O2MassZeroFaceLengthLp
import SquareIce.Analysis.B1A2MassZeroRawMatrixClient

set_option warningAsError true

/-!
# Full vector finite-exponent limits of both raw corrector matrices

The established strong product-`L²` limits and mass-independent row bounds
also give strong convergence of the literal four-row raw matrices in the
Bochner space `Lᵖ(Ω; ℓ²(ℂ⁴))`.  The theorem controls the vector difference
itself, not just the difference of its scalar Euclidean lengths.  No
operator-norm convergence or mass-zero kernel summability is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility
open SquareIce.MassiveMultiplier.MassZeroB1A2Strong.Client
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat

noncomputable section

/-- Pointwise representatives of the physical four-vector subtract almost
everywhere. -/
lemma physicalFaceVector_sub_ae (D : StationaryModel)
    (Y Z : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    (fun ω => physicalFaceVector D Y ω - physicalFaceVector D Z ω) =ᵐ[law D]
      physicalFaceVector D (Y - Z) := by
  have hrows : ∀ᵐ ω ∂law D, ∀ k : Fin 4,
      (Y - Z) k ω = Y k ω - Z k ω := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [Lp.coeFn_sub (Y k) (Z k)] with ω hω
    exact hω
  filter_upwards [hrows] with ω hω
  apply PiLp.ext
  intro k
  change Y k ω - Z k ω = (Y - Z) k ω
  exact (hω k).symm

/-- The `L²` norm of the vector difference is controlled by the complete
product-`L²` matrix norm. -/
theorem physicalFaceVector_sub_eLpNorm_two_le (D : StationaryModel)
    (Y Z : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    eLpNorm (physicalFaceVector D Y - physicalFaceVector D Z) 2 (law D) ≤
      ENNReal.ofReal (4 * ‖Y - Z‖) := by
  have hrows (k : Fin 4) :
      MemLp ((Y - Z) k) 2 (law D) ∧
        eLpNorm ((Y - Z) k) 2 (law D) ≤ ENNReal.ofReal ‖Y - Z‖ := by
    exact ⟨Lp.memLp _, eLpNorm_le_of_norm_le 2 ((Y - Z) k)
      (PiLp.norm_apply_le (Y - Z) k)⟩
  have hvec := memLp_physicalFaceVector_of_rows D 2 (Y - Z)
    (ENNReal.ofReal ‖Y - Z‖) hrows
  calc
    eLpNorm (physicalFaceVector D Y - physicalFaceVector D Z) 2 (law D) =
        eLpNorm (physicalFaceVector D (Y - Z)) 2 (law D) :=
      eLpNorm_congr_ae (physicalFaceVector_sub_ae D Y Z)
    _ ≤ 4 * ENNReal.ofReal ‖Y - Z‖ := hvec.2
    _ = ENNReal.ofReal (4 * ‖Y - Z‖) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num

/-- Strong product-`L²` matrix convergence implies `L²` convergence of the
full physical vector representatives. -/
theorem tendsto_physicalFaceVector_two_of_tendsto (D : StationaryModel)
    (Y : ℕ → PiLp 2 (fun _ : Fin 4 => phaseH D))
    (Z : PiLp 2 (fun _ : Fin 4 => phaseH D))
    (hY : Tendsto Y atTop (𝓝 Z)) :
    Tendsto (fun n => eLpNorm
      (physicalFaceVector D (Y n) - physicalFaceVector D Z) 2 (law D))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun n => Y n - Z) atTop (𝓝 0) := by
    simpa using hY.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => Z) atTop (𝓝 Z))
  have hnorm : Tendsto (fun n => ‖Y n - Z‖) atTop (𝓝 0) := by
    simpa using hz.norm
  have hof : Tendsto (fun n => ENNReal.ofReal (4 * ‖Y n - Z‖)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hnorm.const_mul 4)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hof
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun n => physicalFaceVector_sub_eLpNorm_two_le D (Y n) Z)

/-- The literal first raw four-vector has the exact mass-uniform higher-moment
bound inherited from its four convolution rows. -/
theorem memLp_rawFirstCorrectorMatrix_vector (D : StationaryModel) (r : ℝ≥0)
    [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 1 < r) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    MemLp (physicalFaceVector D (rawFirstCorrectorMatrix D μ (hf2.toLp f))) r (law D) ∧
      eLpNorm (physicalFaceVector D (rawFirstCorrectorMatrix D μ (hf2.toLp f))) r (law D) ≤
        4 * ENNReal.ofReal
          (streamGradientMassUniformConstant r * (eLpNorm f r (law D)).toReal) := by
  rw [rawFirstCorrectorMatrix_eq_phaseFaceMap D hμ, ← phaseFaceMapLp_two]
  apply memLp_physicalFaceVector_of_rows
  intro k
  refine ⟨?_, eLpNorm_streamFaceOne_onL2 D r hr hμ f hf2 hfr k⟩
  exact (memLp_congr_ae (streamFaceOne_ae_eq_of_input_ae_eq D 2 r hμ
    (hf2.toLp f) (hfr.toLp f) (hf2.coeFn_toLp.trans hfr.coeFn_toLp.symm) k)).2
      (Lp.memLp _)

/-- The canonical first mass-zero matrix represents an element of the same
finite-exponent Bochner space. -/
theorem memLp_massZeroFirstCorrectorMatrix_vector (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (physicalFaceVector D (massZeroFirstCorrectorMatrix D (hf2.toLp f))) p (law D) := by
  rw [massZeroFirstCorrectorMatrix_eq_face]
  exact (memLp_physicalFaceVector_of_rows D (p : ℝ≥0∞) _
    (ENNReal.ofReal (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal))
    (fun k => memLp_massZeroFaceOne_row D p hp μ hμpos hμ f hf2 hfp k)).1

/-- The same higher-moment estimate for the second raw convolution matrix. -/
theorem memLp_rawSecondCorrectorMatrix_vector (D : StationaryModel) (r : ℝ≥0)
    [Fact (1 ≤ (r : ℝ≥0∞))] (hr : 1 < r) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    MemLp (physicalFaceVector D (rawSecondCorrectorMatrix D μ (hf2.toLp f))) r (law D) ∧
      eLpNorm (physicalFaceVector D (rawSecondCorrectorMatrix D μ (hf2.toLp f))) r (law D) ≤
        4 * ENNReal.ofReal
          (streamGradientMassUniformConstant r * (eLpNorm f r (law D)).toReal) := by
  rw [rawSecondCorrectorMatrix_eq_phaseFaceMap D hμ, ← phaseFaceMapLp_two]
  apply memLp_physicalFaceVector_of_rows
  intro k
  refine ⟨?_, eLpNorm_streamFaceTwo_onL2 D r hr hμ f hf2 hfr k⟩
  exact (memLp_congr_ae (streamFaceTwo_ae_eq_of_input_ae_eq D 2 r hμ
    (hf2.toLp f) (hfr.toLp f) (hf2.coeFn_toLp.trans hfr.coeFn_toLp.symm) k)).2
      (Lp.memLp _)

/-- The second mass-zero Hodge response lies in the matching Bochner space. -/
theorem memLp_massZeroSecondCorrectorMatrix_vector (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (physicalFaceVector D (massZeroSecondCorrectorMatrix D (hf2.toLp f))) p (law D) := by
  rw [massZeroSecondCorrectorMatrix_eq_face]
  exact (memLp_physicalFaceVector_of_rows D (p : ℝ≥0∞) _
    (ENNReal.ofReal (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal))
    (fun k => memLp_massZeroFaceTwo_row D p hp μ hμpos hμ f hf2 hfp k)).1

/-- Strong `Lᵖ(Ω; ℓ²(ℂ⁴))` convergence of the literal first raw matrix. -/
theorem tendsto_rawFirstCorrectorMatrix_vector_eLpNorm
    (D : StationaryModel) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    Tendsto (fun n => eLpNorm
      (physicalFaceVector D (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f)) -
        physicalFaceVector D (massZeroFirstCorrectorMatrix D (hf2.toLp f))) p (law D))
      atTop (𝓝 0) := by
  have hr : 1 < r := hp.trans hpr
  have hprEN : (p : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hpr
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ne_of_gt (by exact_mod_cast zero_lt_one.trans hp)
  have hfp : MemLp f p (law D) := hfr.mono_exponent hprEN.le
  let C : ℝ := streamGradientMassUniformConstant r * (eLpNorm f r (law D)).toReal
  have hraw (n : ℕ) := memLp_rawFirstCorrectorMatrix_vector D r hr (hμpos n) f hf2 hfr
  have hmass := memLp_massZeroFirstCorrectorMatrix_vector D p hp μ hμpos hμ f hf2 hfp
  exact tendsto_eLpNorm_of_tendsto_two_of_uniform Fact.out hp0 ENNReal.coe_ne_top
    hprEN ENNReal.coe_ne_top _ _ (4 * ENNReal.ofReal C) (by finiteness)
    (fun n => (hraw n).1.aestronglyMeasurable) hmass (fun n => (hraw n).2)
    (tendsto_physicalFaceVector_two_of_tendsto D _ _
      (tendsto_massZeroFirstCorrectorMatrix D μ hμpos hμ (hf2.toLp f)))

/-- Native Bochner-space consumer of the first matrix limit. -/
theorem exists_Lp_tendsto_rawFirstCorrectorMatrix_vector
    (D : StationaryModel) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    ∃ (hraw : ∀ n, MemLp
      (physicalFaceVector D (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f))) p (law D))
      (hmass : MemLp
        (physicalFaceVector D (massZeroFirstCorrectorMatrix D (hf2.toLp f))) p (law D)),
      Tendsto (fun n => (hraw n).toLp
        (physicalFaceVector D (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f)))) atTop
        (𝓝 (hmass.toLp
          (physicalFaceVector D (massZeroFirstCorrectorMatrix D (hf2.toLp f))))) := by
  have hr : 1 < r := hp.trans hpr
  have hprEN : (p : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hpr
  have hfp : MemLp f p (law D) := hfr.mono_exponent hprEN.le
  let hraw : ∀ n, MemLp
      (physicalFaceVector D (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f))) p (law D) :=
    fun n => (memLp_rawFirstCorrectorMatrix_vector D r hr (hμpos n) f hf2 hfr).1.mono_exponent
      hprEN.le
  let hmass := memLp_massZeroFirstCorrectorMatrix_vector D p hp μ hμpos hμ f hf2 hfp
  refine ⟨hraw, hmass, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hraw _ hmass).2
    (tendsto_rawFirstCorrectorMatrix_vector_eLpNorm D p r hp hpr μ hμpos hμ f hf2 hfr)

/-- Strong `Lᵖ(Ω; ℓ²(ℂ⁴))` convergence of the second raw matrix. -/
theorem tendsto_rawSecondCorrectorMatrix_vector_eLpNorm
    (D : StationaryModel) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    Tendsto (fun n => eLpNorm
      (physicalFaceVector D (rawSecondCorrectorMatrix D (μ n) (hf2.toLp f)) -
        physicalFaceVector D (massZeroSecondCorrectorMatrix D (hf2.toLp f))) p (law D))
      atTop (𝓝 0) := by
  have hr : 1 < r := hp.trans hpr
  have hprEN : (p : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hpr
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ne_of_gt (by exact_mod_cast zero_lt_one.trans hp)
  have hfp : MemLp f p (law D) := hfr.mono_exponent hprEN.le
  let C : ℝ := streamGradientMassUniformConstant r * (eLpNorm f r (law D)).toReal
  have hraw (n : ℕ) := memLp_rawSecondCorrectorMatrix_vector D r hr (hμpos n) f hf2 hfr
  have hmass := memLp_massZeroSecondCorrectorMatrix_vector D p hp μ hμpos hμ f hf2 hfp
  exact tendsto_eLpNorm_of_tendsto_two_of_uniform Fact.out hp0 ENNReal.coe_ne_top
    hprEN ENNReal.coe_ne_top _ _ (4 * ENNReal.ofReal C) (by finiteness)
    (fun n => (hraw n).1.aestronglyMeasurable) hmass (fun n => (hraw n).2)
    (tendsto_physicalFaceVector_two_of_tendsto D _ _
      (tendsto_massZeroSecondCorrectorMatrix D μ hμpos hμ (hf2.toLp f)))

/-- Native Bochner-space consumer of the second matrix limit. -/
theorem exists_Lp_tendsto_rawSecondCorrectorMatrix_vector
    (D : StationaryModel) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    ∃ (hraw : ∀ n, MemLp
      (physicalFaceVector D (rawSecondCorrectorMatrix D (μ n) (hf2.toLp f))) p (law D))
      (hmass : MemLp
        (physicalFaceVector D (massZeroSecondCorrectorMatrix D (hf2.toLp f))) p (law D)),
      Tendsto (fun n => (hraw n).toLp
        (physicalFaceVector D (rawSecondCorrectorMatrix D (μ n) (hf2.toLp f)))) atTop
        (𝓝 (hmass.toLp
          (physicalFaceVector D (massZeroSecondCorrectorMatrix D (hf2.toLp f))))) := by
  have hr : 1 < r := hp.trans hpr
  have hprEN : (p : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hpr
  have hfp : MemLp f p (law D) := hfr.mono_exponent hprEN.le
  let hraw : ∀ n, MemLp
      (physicalFaceVector D (rawSecondCorrectorMatrix D (μ n) (hf2.toLp f))) p (law D) :=
    fun n => (memLp_rawSecondCorrectorMatrix_vector D r hr (hμpos n) f hf2 hfr).1.mono_exponent
      hprEN.le
  let hmass := memLp_massZeroSecondCorrectorMatrix_vector D p hp μ hμpos hμ f hf2 hfp
  refine ⟨hraw, hmass, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hraw _ hmass).2
    (tendsto_rawSecondCorrectorMatrix_vector_eLpNorm D p r hp hpr μ hμpos hμ f hf2 hfr)

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp
