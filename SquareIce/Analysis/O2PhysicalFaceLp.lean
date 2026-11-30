import SquareIce.Analysis.StreamGradientEqMul3FiniteP

/-!
# O2: pointwise Euclidean face norm

The existing estimates use a finite product of scalar Lp spaces. The paper
uses the Lp norm of the pointwise Euclidean four-face gradient. We compare
these two norms without changing the stationary action, the corrector,
the mass, or the four gradient components.

This independent development module is pending Lean elaboration and an axiom
audit. It does not assert agreement of the Lp and L2 corrector representatives.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.MassiveHeat

noncomputable section

/-- The pointwise Euclidean length of the four face components. -/
def faceLength (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) (ω : PhaseAugmented.Ω) : ℝ :=
  Real.sqrt (∑ k : Fin 4, ‖v k ω‖ ^ 2)

/-- The scalar Lp norm of the pointwise Euclidean length. -/
def physicalFaceLpNorm (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) : ℝ :=
  (eLpNorm (faceLength D p v) p (law D)).toReal

lemma faceLength_le_sum (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) (ω : PhaseAugmented.Ω) :
    faceLength D p v ω ≤ ∑ k : Fin 4, ‖v k ω‖ := by
  unfold faceLength
  simp only [Fin.sum_univ_four]
  have h0 := norm_nonneg (v 0 ω)
  have h1 := norm_nonneg (v 1 ω)
  have h2 := norm_nonneg (v 2 ω)
  have h3 := norm_nonneg (v 3 ω)
  have hs : 0 ≤ ‖v 0 ω‖ + ‖v 1 ω‖ + ‖v 2 ω‖ + ‖v 3 ω‖ := by positivity
  have hsq : ‖v 0 ω‖ ^ 2 + ‖v 1 ω‖ ^ 2 + ‖v 2 ω‖ ^ 2 + ‖v 3 ω‖ ^ 2 ≤
      (‖v 0 ω‖ + ‖v 1 ω‖ + ‖v 2 ω‖ + ‖v 3 ω‖) ^ 2 := by
    nlinarith only [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
      mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]
  -- The parenthesization of Fin.sum_univ_four is immaterial.
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hs] at h
  simpa only [add_assoc] using h

/-- Minkowski in the physical probability space, before taking toReal. -/
theorem eLpNorm_faceLength_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) :
    eLpNorm (faceLength D p v) p (law D) ≤
      ∑ k : Fin 4, eLpNorm (v k) p (law D) := by
  classical
  calc
    eLpNorm (faceLength D p v) p (law D) ≤
        eLpNorm (∑ k : Fin 4, fun ω => ‖v k ω‖) p (law D) := by
      apply eLpNorm_mono_ae
      exact ae_of_all _ fun ω => by
        simp only [Finset.sum_apply, Real.norm_eq_abs]
        have hl : 0 ≤ faceLength D p v ω := Real.sqrt_nonneg _
        rw [abs_of_nonneg hl,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        exact faceLength_le_sum D p v ω
    _ ≤ ∑ k : Fin 4, eLpNorm (fun ω => ‖v k ω‖) p (law D) := by
      apply eLpNorm_sum_le _ (Fact.out : 1 ≤ p)
      intro k _
      exact (Lp.aestronglyMeasurable (v k)).norm
    _ = ∑ k : Fin 4, eLpNorm (v k) p (law D) := by
      simp only [eLpNorm_norm]

lemma eLpNorm_faceLength_lt_top (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) :
    eLpNorm (faceLength D p v) p (law D) < ∞ := by
  have hfinite (k : Fin 4) : eLpNorm (v k) p (law D) ≠ ∞ :=
    (Lp.eLpNorm_lt_top (v k)).ne
  have hs : (∑ k : Fin 4, eLpNorm (v k) p (law D)) ≠ ∞ := by
    exact ENNReal.sum_ne_top.2 fun k _ => hfinite k
  exact (eLpNorm_faceLength_le D p v).trans_lt (lt_top_iff_ne_top.mpr hs)

/-- The Euclidean length is measurable and belongs to the stated Lp space.
In particular the subsequent use of toReal never hides an infinite norm. -/
theorem memLp_faceLength (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) :
    MemLp (faceLength D p v) p (law D) := by
  let P : PhaseAugmented.Ω → PiLp 2 (fun _ : Fin 4 => ℂ) :=
    fun x => (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm
      (fun k => v k x)
  have hP : AEStronglyMeasurable P (law D) := by
    unfold P
    apply (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin 4 => ℂ)).symm.continuous.comp_aestronglyMeasurable
    exact (aemeasurable_pi_lambda _
      fun k => (Lp.aestronglyMeasurable (v k)).aemeasurable).aestronglyMeasurable
  have hlen : faceLength D p v = fun x => ‖P x‖ := by
    funext x
    unfold faceLength
    have hsq : (∑ k : Fin 4, ‖v k x‖ ^ 2) = ‖P x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine ⟨?_, eLpNorm_faceLength_lt_top D p v⟩
  rw [hlen]
  exact hP.norm

/-- A uniform dimension-four comparison. No relation between p and 2 is
needed beyond p ≥ 1. The constant is deliberately not optimized. -/
theorem physicalFaceLpNorm_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D))) :
    physicalFaceLpNorm D p v ≤ 4 * ‖v‖ := by
  have hfinite (k : Fin 4) : eLpNorm (v k) p (law D) ≠ ∞ :=
    (Lp.eLpNorm_lt_top (v k)).ne
  have hs : (∑ k : Fin 4, eLpNorm (v k) p (law D)) ≠ ∞ := by
    exact ENNReal.sum_ne_top.2 fun k _ => hfinite k
  calc
    physicalFaceLpNorm D p v ≤
        (∑ k : Fin 4, eLpNorm (v k) p (law D)).toReal :=
      ENNReal.toReal_mono hs (eLpNorm_faceLength_le D p v)
    _ = ∑ k : Fin 4, ‖v k‖ := by
      rw [ENNReal.toReal_sum (fun k _ => hfinite k)]
      simp only [Lp.norm_def]
    _ ≤ ∑ _k : Fin 4, ‖v‖ :=
      Finset.sum_le_sum fun k _ => PiLp.norm_apply_le v k
    _ = 4 * ‖v‖ := by simp only [Fin.sum_univ_four]; ring

/-- Physical-norm version of the first gradient estimate. -/
theorem eqMul1OnePhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    physicalFaceLpNorm D p (phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)) ≤
      (4 * streamGradientMassUniformConstant p) * ‖ψ‖ := by
  calc
    _ ≤ 4 * ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)‖ :=
      physicalFaceLpNorm_le D p _
    _ ≤ 4 * (streamGradientMassUniformConstant p * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_correctorOne_vector_massUniform D p hp hμ ψ) (by norm_num)
    _ = _ := by ring

/-- Physical-norm version of the second gradient estimate. -/
theorem eqMul1TwoPhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    physicalFaceLpNorm D p (phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)) ≤
      (4 * streamGradientMassUniformConstant p) * ‖ψ‖ := by
  calc
    _ ≤ 4 * ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)‖ :=
      physicalFaceLpNorm_le D p _
    _ ≤ 4 * (streamGradientMassUniformConstant p * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_correctorTwo_vector_massUniform D p hp hμ ψ) (by norm_num)
    _ = _ := by ring

/-- The summed difference estimate in the same physical norm, first corrector. -/
theorem eqMul3OnePhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (∑ a ∈ cardinalDirectionFinset, physicalFaceLpNorm D p
      (phaseFaceDifferenceLp D p (directionVector a)
        (phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)))) ≤
      (4 * streamGradientMassUniformConstant p) * nearestNeighbourInputSeminorm D p ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [phaseFaceDifference_streamCorrectorOne D p hμ]
  exact eqMul1OnePhysical D p hp hμ _

/-- The summed difference estimate in the same physical norm, second corrector. -/
theorem eqMul3TwoPhysical (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (∑ a ∈ cardinalDirectionFinset, physicalFaceLpNorm D p
      (phaseFaceDifferenceLp D p (directionVector a)
        (phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)))) ≤
      (4 * streamGradientMassUniformConstant p) * nearestNeighbourInputSeminorm D p ψ := by
  unfold nearestNeighbourInputSeminorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [phaseFaceDifference_streamCorrectorTwo D p hμ]
  exact eqMul1TwoPhysical D p hp hμ _

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
