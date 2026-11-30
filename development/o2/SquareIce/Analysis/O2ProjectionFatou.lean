import SquareIce.Analysis.O2ManuscriptMultiplier
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# O2: the Fatou step for the mass-zero projection estimate

The source proof of celmult takes an L2 limit, not an operator-norm limit
at mass zero. We formalize preservation of a uniform Lp bound under this
L2 convergence, and apply it to each literal massive gradient row.

The L2 convergence to the intended projection is a separate obligation;
this file does not assert that convergence or construct the cell field.
Pending Lean elaboration and the independent audit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.FinitePVector
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility

noncomputable section

/-- Strong L2 convergence and a uniform extended Lp norm bound suffice.
This version retains the extended norm until after finiteness is proved. -/
theorem memLp_of_tendsto_L2_uniform_eLpNorm {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {P : Measure X}
    (p : ℝ≥0∞) (C : ℝ≥0∞) (hC : C < ∞)
    (v : ℕ → Lp E 2 P) (w : Lp E 2 P)
    (hlim : Tendsto v atTop (𝓝 w))
    (hv : ∀ n, eLpNorm (v n) p P ≤ C) :
    MemLp w p P ∧ eLpNorm w p P ≤ C := by
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, _hns, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hf := eLpNorm_lim_le_liminf_eLpNorm
    (p := p) (μ := P) (f := fun n => (v (ns n) : X → E))
    (fun n => Lp.aestronglyMeasurable (v (ns n))) (w : X → E) hae
  have hle : eLpNorm w p P ≤ C := hf.trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hv (ns n)))
  exact ⟨⟨Lp.aestronglyMeasurable w, hle.trans_lt hC⟩, hle⟩

/-- A real bound on a finite Lp vector is a bound on its extended Lp norm. -/
lemma eLpNorm_le_of_norm_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {P : Measure X}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp E p P) {C : ℝ}
    (h : ‖v‖ ≤ C) : eLpNorm v p P ≤ ENNReal.ofReal C := by
  have h' := ENNReal.ofReal_le_ofReal h
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)] at h'
  exact h'

/-- The first actual gradient row satisfies the mass-independent bound,
measured at p on the representative constructed in L2. -/
theorem eLpNorm_streamFaceOne_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) :
    eLpNorm (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f)) k)
      p (law D) ≤ ENNReal.ofReal
      (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  rw [eLpNorm_congr_ae (streamFaceOne_ae_eq_of_input_ae_eq D 2 p hμ
    (hf2.toLp f) (hfp.toLp f) (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm) k)]
  apply eLpNorm_le_of_norm_le
  rw [← Lp.norm_toLp f hfp]
  exact (PiLp.norm_apply_le _ k).trans
    (norm_correctorOne_vector_massUniform D p hp hμ (hfp.toLp f))

/-- The second actual gradient row, with the same exponent-only constant. -/
theorem eLpNorm_streamFaceTwo_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) :
    eLpNorm (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f)) k)
      p (law D) ≤ ENNReal.ofReal
      (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  rw [eLpNorm_congr_ae (streamFaceTwo_ae_eq_of_input_ae_eq D 2 p hμ
    (hf2.toLp f) (hfp.toLp f) (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm) k)]
  apply eLpNorm_le_of_norm_le
  rw [← Lp.norm_toLp f hfp]
  exact (PiLp.norm_apply_le _ k).trans
    (norm_correctorTwo_vector_massUniform D p hp hμ (hfp.toLp f))

/-- For the literal first gradient row, any L2 limit along positive masses
retains the uniform Lp estimate. In celmult, the L2 limit still has to be
identified with the corresponding component of the orthogonal projection. -/
theorem streamFaceOne_L2_limit_memLp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) (w : phaseH D)
    (hlim : Tendsto (fun n =>
      phaseFaceMapLp D 2 (streamCorrectorOne D 2 (m n) (hf2.toLp f)) k)
      atTop (𝓝 w)) :
    MemLp w p (law D) ∧ (eLpNorm w p (law D)).toReal ≤
      streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal := by
  let C : ℝ := streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal
  have hC : 0 ≤ C := mul_nonneg (streamGradientMassUniformConstant_nonneg p)
    ENNReal.toReal_nonneg
  obtain ⟨hw, hbound⟩ := memLp_of_tendsto_L2_uniform_eLpNorm p
    (ENNReal.ofReal C) ENNReal.ofReal_lt_top _ w hlim
    (fun n => eLpNorm_streamFaceOne_onL2 D p hp (hm n) f hf2 hfp k)
  refine ⟨hw, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal hC] at hreal

/-- The corresponding Fatou step for the second gradient row. -/
theorem streamFaceTwo_L2_limit_memLp (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) (w : phaseH D)
    (hlim : Tendsto (fun n =>
      phaseFaceMapLp D 2 (streamCorrectorTwo D 2 (m n) (hf2.toLp f)) k)
      atTop (𝓝 w)) :
    MemLp w p (law D) ∧ (eLpNorm w p (law D)).toReal ≤
      streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal := by
  let C : ℝ := streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal
  have hC : 0 ≤ C := mul_nonneg (streamGradientMassUniformConstant_nonneg p)
    ENNReal.toReal_nonneg
  obtain ⟨hw, hbound⟩ := memLp_of_tendsto_L2_uniform_eLpNorm p
    (ENNReal.ofReal C) ENNReal.ofReal_lt_top _ w hlim
    (fun n => eLpNorm_streamFaceTwo_onL2 D p hp (hm n) f hf2 hfp k)
  refine ⟨hw, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal hC] at hreal

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou
