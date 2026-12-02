import SquareIce.Analysis.O2MassZeroFaceEqMul3
import SquareIce.Analysis.O2ProjectionFatou

set_option warningAsError true

/-!
# Finite-exponent physical norm for the mass-zero face response

The strong `L²` convergence in `O2MassZeroFaceEqMul3` and the existing
mass-uniform row estimates give `Lᵖ` membership by Fatou on the original
augmented probability space.  We assemble the four scalar rows into the
pointwise Euclidean face length and obtain mass-zero `eq:mul3` with exactly
the same physical norm and input seminorm as the manuscript estimate.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-- The four scalar representatives as one pointwise Euclidean vector. -/
def physicalFaceVector (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 4 => phaseH D)) (ω : Ω) :
    PiLp 2 (fun _ : Fin 4 => ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm
    (fun k => Y k ω)

@[simp] lemma physicalFaceVector_apply (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 4 => phaseH D)) (ω : Ω) (k : Fin 4) :
    physicalFaceVector D Y ω k = Y k ω := rfl

/-- The pointwise norm of this vector is exactly the earlier `faceLength`. -/
lemma faceLength_eq_norm_physicalFaceVector (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 4 => phaseH D)) (ω : Ω) :
    faceLength D 2 Y ω = ‖physicalFaceVector D Y ω‖ := by
  unfold faceLength physicalFaceVector
  have hsq : (∑ k : Fin 4, ‖Y k ω‖ ^ 2) =
      ‖(PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm
        (fun k => Y k ω)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Assemble four scalar `Lᵖ` rows into a Euclidean vector and prove the
uniform dimension-four comparison. -/
theorem memLp_physicalFaceVector_of_rows (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Y : PiLp 2 (fun _ : Fin 4 => phaseH D))
    (C : ℝ≥0∞)
    (h : ∀ k : Fin 4, MemLp (Y k) p (law D) ∧ eLpNorm (Y k) p (law D) ≤ C) :
    MemLp (physicalFaceVector D Y) p (law D) ∧
      eLpNorm (physicalFaceVector D Y) p (law D) ≤ 4 * C := by
  refine ⟨memLp_piLp_iff.2 (fun k => ?_), ?_⟩
  · simpa only [physicalFaceVector_apply] using (h k).1
  calc
    eLpNorm (physicalFaceVector D Y) p (law D) ≤
        eLpNorm (∑ k : Fin 4, fun ω => ‖Y k ω‖) p (law D) := by
      apply eLpNorm_mono_ae_real
      exact ae_of_all _ fun ω => by
        simpa only [Finset.sum_apply, physicalFaceVector_apply] using
          piLp_norm_le_sum_norm (physicalFaceVector D Y ω)
    _ ≤ ∑ k : Fin 4, eLpNorm (fun ω => ‖Y k ω‖) p (law D) := by
      apply eLpNorm_sum_le _ (Fact.out : 1 ≤ p)
      intro k _hk
      exact (h k).1.aestronglyMeasurable.norm
    _ = ∑ k : Fin 4, eLpNorm (Y k) p (law D) := by
      simp only [eLpNorm_norm]
    _ ≤ ∑ _k : Fin 4, C := Finset.sum_le_sum fun k _hk => (h k).2
    _ = 4 * C := by
      simp only [Fin.sum_univ_four]
      abel_nf
      rw [nsmul_eq_mul, Nat.cast_ofNat]

/-- The corresponding membership and extended-norm estimate for the literal
Euclidean face length. -/
theorem memLp_faceLength_of_rows (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Y : PiLp 2 (fun _ : Fin 4 => phaseH D))
    (C : ℝ≥0∞)
    (h : ∀ k : Fin 4, MemLp (Y k) p (law D) ∧ eLpNorm (Y k) p (law D) ≤ C) :
    MemLp (faceLength D 2 Y) p (law D) ∧
      eLpNorm (faceLength D 2 Y) p (law D) ≤ 4 * C := by
  obtain ⟨hmem, hbound⟩ := memLp_physicalFaceVector_of_rows D p Y C h
  have hlen : faceLength D 2 Y = fun ω => ‖physicalFaceVector D Y ω‖ :=
    funext (faceLength_eq_norm_physicalFaceVector D Y)
  rw [hlen]
  refine ⟨hmem.norm, ?_⟩
  simpa only [eLpNorm_norm] using hbound

/-- Every row of the first canonical mass-zero face response inherits its
uniform finite-exponent bound from the positive-mass correctors. -/
theorem memLp_massZeroFaceOne_row (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) :
    MemLp (massZeroFaceOne D (hf2.toLp f) k) p (law D) ∧
      eLpNorm (massZeroFaceOne D (hf2.toLp f) k) p (law D) ≤
        ENNReal.ofReal
          (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  have hlim := ((PiLp.proj 2 (fun _ : Fin 4 => phaseH D) k :
      PiLp 2 (fun _ : Fin 4 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp
    (tendsto_massZeroFaceOne D m hm hm0 (hf2.toLp f))
  obtain ⟨hmem, hreal⟩ := streamFaceOne_L2_limit_memLp D p hp m hm f hf2 hfp k
    (massZeroFaceOne D (hf2.toLp f) k) (by
      simpa only [Function.comp_def, phaseFaceMapLp_two, PiLp.proj_apply] using hlim)
  refine ⟨hmem, ?_⟩
  calc
    eLpNorm (massZeroFaceOne D (hf2.toLp f) k) p (law D) =
        ENNReal.ofReal
          (eLpNorm (massZeroFaceOne D (hf2.toLp f) k) p (law D)).toReal :=
      (ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- Every row of the second canonical mass-zero face response has the same
finite-exponent bound. -/
theorem memLp_massZeroFaceTwo_row (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (k : Fin 4) :
    MemLp (massZeroFaceTwo D (hf2.toLp f) k) p (law D) ∧
      eLpNorm (massZeroFaceTwo D (hf2.toLp f) k) p (law D) ≤
        ENNReal.ofReal
          (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  have hlim := ((PiLp.proj 2 (fun _ : Fin 4 => phaseH D) k :
      PiLp 2 (fun _ : Fin 4 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp
    (tendsto_massZeroFaceTwo D m hm hm0 (hf2.toLp f))
  obtain ⟨hmem, hreal⟩ := streamFaceTwo_L2_limit_memLp D p hp m hm f hf2 hfp k
    (massZeroFaceTwo D (hf2.toLp f) k) (by
      simpa only [Function.comp_def, phaseFaceMapLp_two, PiLp.proj_apply] using hlim)
  refine ⟨hmem, ?_⟩
  calc
    eLpNorm (massZeroFaceTwo D (hf2.toLp f) k) p (law D) =
        ENNReal.ofReal
          (eLpNorm (massZeroFaceTwo D (hf2.toLp f) k) p (law D)).toReal :=
      (ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- Physical Euclidean face-length estimate for the first mass-zero response. -/
theorem memLp_massZeroFaceOne_length (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2 (massZeroFaceOne D (hf2.toLp f))) p (law D) ∧
      (eLpNorm (faceLength D 2 (massZeroFaceOne D (hf2.toLp f))) p (law D)).toReal ≤
        4 * (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  let C : ℝ := streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal
  have hC : 0 ≤ C := mul_nonneg (streamGradientMassUniformConstant_nonneg p)
    ENNReal.toReal_nonneg
  obtain ⟨hmem, hbound⟩ := memLp_faceLength_of_rows D (p : ℝ≥0∞)
    (massZeroFaceOne D (hf2.toLp f)) (ENNReal.ofReal C)
    (fun k => memLp_massZeroFaceOne_row D p hp m hm hm0 f hf2 hfp k)
  refine ⟨hmem, ?_⟩
  have hreal := ENNReal.toReal_mono (by finiteness : 4 * ENNReal.ofReal C ≠ ∞) hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC, C] using hreal

/-- Physical Euclidean face-length estimate for the second mass-zero response. -/
theorem memLp_massZeroFaceTwo_length (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2 (massZeroFaceTwo D (hf2.toLp f))) p (law D) ∧
      (eLpNorm (faceLength D 2 (massZeroFaceTwo D (hf2.toLp f))) p (law D)).toReal ≤
        4 * (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal) := by
  let C : ℝ := streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal
  have hC : 0 ≤ C := mul_nonneg (streamGradientMassUniformConstant_nonneg p)
    ENNReal.toReal_nonneg
  obtain ⟨hmem, hbound⟩ := memLp_faceLength_of_rows D (p : ℝ≥0∞)
    (massZeroFaceTwo D (hf2.toLp f)) (ENNReal.ofReal C)
    (fun k => memLp_massZeroFaceTwo_row D p hp m hm hm0 f hf2 hfp k)
  refine ⟨hmem, ?_⟩
  have hreal := ENNReal.toReal_mono (by finiteness : 4 * ENNReal.ofReal C ≠ ∞) hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC, C] using hreal


/-- The `MemLp.toLp` representative of a genuine translated input difference
is exactly the difference in the augmented `Lᵖ` space. -/
theorem inputDifference_toLp (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lattice)
    (f : Ω → ℂ) (hfp : MemLp f p (law D)) :
    (memLp_inputDifference D p a f hfp).toLp
        (fun x => f (augTranslate a x) - f x) =
      translateLp D p a (hfp.toLp f) - hfp.toLp f := by
  apply Lp.ext
  have ht : (fun x => hfp.toLp f (augTranslate a x)) =ᵐ[law D]
      (fun x => f (augTranslate a x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D a).quasiMeasurePreserving.ae_eq_comp
        hfp.coeFn_toLp
  filter_upwards [(memLp_inputDifference D p a f hfp).coeFn_toLp,
    translateDifference_ae D p a (hfp.toLp f), hfp.coeFn_toLp, ht]
    with x hx hd hf htx
  rw [hx, hd, hf, htx]

/-- **Mass-zero `eq:mul3` at every finite `1 < p < ∞`, first source.**
The output is the Euclidean length of the actual four-face response of the
`L²`-defined source, and all norms are measured at exponent `p` on that same
representative. -/
theorem massZeroFaceEqMul3One_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (massZeroFaceOne D (hf2.toLp f)))) p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  let g : Ω → ℂ := fun x => f (augTranslate (directionVector a) x) - f x
  have hg2 : MemLp g 2 (law D) := memLp_inputDifference D 2 _ f hf2
  have hgp : MemLp g p (law D) := memLp_inputDifference D p _ f hfp
  have hv2 : hg2.toLp g = translateLp D 2 (directionVector a) (hf2.toLp f) - hf2.toLp f := by
    exact inputDifference_toLp D 2 (directionVector a) f hf2
  rw [phaseFaceDifference_massZeroFaceOne D m hm hm0, ← hv2]
  simpa only [g, mul_assoc] using
    (memLp_massZeroFaceOne_length D p hp m hm hm0 g hg2 hgp).2

/-- **Mass-zero `eq:mul3` at every finite `1 < p < ∞`, second source.** -/
theorem massZeroFaceEqMul3Two_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (massZeroFaceTwo D (hf2.toLp f)))) p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _ha
  let g : Ω → ℂ := fun x => f (augTranslate (directionVector a) x) - f x
  have hg2 : MemLp g 2 (law D) := memLp_inputDifference D 2 _ f hf2
  have hgp : MemLp g p (law D) := memLp_inputDifference D p _ f hfp
  have hv2 : hg2.toLp g = translateLp D 2 (directionVector a) (hf2.toLp f) - hf2.toLp f := by
    exact inputDifference_toLp D 2 (directionVector a) f hf2
  rw [phaseFaceDifference_massZeroFaceTwo D m hm hm0, ← hv2]
  simpa only [g, mul_assoc] using
    (memLp_massZeroFaceTwo_length D p hp m hm hm0 g hg2 hgp).2


/-- Sequence-free consumer form of the first physical mass-zero estimate.
The proof internally uses the standard sequence `1 / (n + 1)`; the projected
response itself is independent of that choice. -/
theorem massZeroFaceEqMul3OnePhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (massZeroFaceOne D (hf2.toLp f)))) p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  let m : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hm : ∀ n, 0 < m n := by
    intro n
    dsimp [m]
    positivity
  have hm0 : Tendsto m atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact massZeroFaceEqMul3One_onL2 D p hp m hm hm0 f hf2 hfp

/-- Sequence-free consumer form of the second physical mass-zero estimate. -/
theorem massZeroFaceEqMul3TwoPhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (massZeroFaceTwo D (hf2.toLp f)))) p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  let m : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hm : ∀ n, 0 < m n := by
    intro n
    dsimp [m]
    positivity
  have hm0 : Tendsto m atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact massZeroFaceEqMul3Two_onL2 D p hp m hm hm0 f hf2 hfp

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp
