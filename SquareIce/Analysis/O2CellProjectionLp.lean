import SquareIce.Analysis.O2ForwardProjection
import SquareIce.Analysis.O2ProjectionFatou
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# O2: Lp estimate for the actual stationary forward projection

The estimate is obtained from the genuine massive face estimates and the
strong limit for the two forward components. We retain the Euclidean
pointwise norm on the augmented probability space. This is the complex
L2 version of celmult for the two constant-vector sources. The real
subspace identification and the other Hodge projection are separate tasks.
Pending elaboration and audit.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open MeasureTheory Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CellProjectionLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.FinitePVector
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou

noncomputable section

private lemma scale_ne_zero : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  intro h
  have hs := SquareIce.Stream.faceScale_sq
  rw [h] at hs
  norm_num at hs

/-- Undoing the face scaling in the two unshifted rows is exact. -/
lemma forwardGradient_zero_eq_face (D : StationaryModel) (u : phaseH D) :
    forwardGradient D u 0 =
      (SquareIce.Stream.faceScale : ℂ)⁻¹ • phaseFaceMap D u 0 := by
  rw [phaseFace_zero_eq_forwardGradient, smul_smul, inv_mul_cancel₀ scale_ne_zero, one_smul]

lemma forwardGradient_one_eq_face (D : StationaryModel) (u : phaseH D) :
    forwardGradient D u 1 =
      (-(SquareIce.Stream.faceScale : ℂ))⁻¹ • phaseFaceMap D u 3 := by
  rw [phaseFace_three_eq_forwardGradient, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr scale_ne_zero), one_smul]

/-- Scalar multiplication of the actual L2 representative has the exact
extended Lp norm at any requested exponent. -/
lemma eLpNorm_phase_smul (D : StationaryModel) (p : ℝ≥0∞)
    (c : ℂ) (u : phaseH D) :
    eLpNorm (c • u : phaseH D) p (law D) = ‖c‖ₑ * eLpNorm u p (law D) := by
  rw [eLpNorm_congr_ae (Lp.coeFn_smul c u), eLpNorm_const_smul]

/-- Both ordinary forward rows have the same uniform bound obtained from
rows zero and three of the four-face operator. -/
theorem eLpNorm_forwardGradient_le (D : StationaryModel) (p : ℝ≥0∞)
    (u : phaseH D) (C : ℝ≥0∞)
    (h : ∀ k : Fin 4, eLpNorm (phaseFaceMap D u k) p (law D) ≤ C)
    (k : Fin 2) :
    eLpNorm (forwardGradient D u k) p (law D) ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ₑ * C := by
  fin_cases k
  · change eLpNorm (forwardGradient D u 0) p (law D) ≤ _
    rw [forwardGradient_zero_eq_face, eLpNorm_phase_smul]
    exact mul_le_mul_of_nonneg_left (h 0) (by positivity)
  · change eLpNorm (forwardGradient D u 1) p (law D) ≤ _
    rw [forwardGradient_one_eq_face, eLpNorm_phase_smul]
    simp only [inv_neg, enorm_neg]
    exact mul_le_mul_of_nonneg_left (h 3) (by positivity)

/-- Interpret the two L2 components as a single pointwise Euclidean
two-vector, on the original augmented measure. -/
def forwardField (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (ω : Ω) :
    PiLp 2 (fun _ : Fin 2 => ℂ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm (fun k => Y k ω)

@[simp] lemma forwardField_apply (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (ω : Ω) (k : Fin 2) :
    forwardField D Y ω k = Y k ω := rfl

/-- A bound on both components yields a physical Euclidean Lp bound,
not merely a norm in a product of scalar Lp spaces. -/
theorem memLp_forwardField_of_rows (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (Y : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (C : ℝ≥0∞)
    (h : ∀ k : Fin 2, MemLp (Y k) p (law D) ∧ eLpNorm (Y k) p (law D) ≤ C) :
    MemLp (forwardField D Y) p (law D) ∧
      eLpNorm (forwardField D Y) p (law D) ≤ 2 * C := by
  refine ⟨memLp_piLp_iff.2 (fun k => ?_), ?_⟩
  · simpa only [forwardField_apply] using (h k).1
  calc
    eLpNorm (forwardField D Y) p (law D) ≤
        eLpNorm (∑ k : Fin 2, fun ω => ‖Y k ω‖) p (law D) := by
      apply eLpNorm_mono_ae_real
      exact ae_of_all _ fun ω => by
        simpa only [Finset.sum_apply, forwardField_apply] using
          piLp_norm_le_sum_norm (forwardField D Y ω)
    _ ≤ ∑ k : Fin 2, eLpNorm (fun ω => ‖Y k ω‖) p (law D) := by
      apply eLpNorm_sum_le _ (Fact.out : 1 ≤ p)
      intro k _
      exact (Lp.aestronglyMeasurable (Y k)).norm
    _ = ∑ k : Fin 2, eLpNorm (Y k) p (law D) := by simp only [eLpNorm_norm]
    _ ≤ ∑ _k : Fin 2, C := Finset.sum_le_sum fun k _ => (h k).2
    _ = 2 * C := by simp only [Fin.sum_univ_two, two_mul]

/-- The common bound for one ordinary forward row, at the actual input
and requested exponent. It is finite and independent of positive mass. -/
def forwardRowBudget (D : StationaryModel) (p : ℝ≥0)
    (f : Ω → ℂ) : ℝ≥0∞ :=
  ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ₑ *
    ENNReal.ofReal (streamGradientMassUniformConstant p * (eLpNorm f p (law D)).toReal)

lemma forwardRowBudget_lt_top (D : StationaryModel) (p : ℝ≥0) (f : Ω → ℂ) :
    forwardRowBudget D p f < ∞ := by
  unfold forwardRowBudget
  finiteness

/-- celmult for the first constant-vector source on the complexified
augmented space, including membership of the physical vector in Lp. -/
theorem memLp_projectedStreamOne (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    let Y := (forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D (hf2.toLp f))
    MemLp (forwardField D Y) p (law D) ∧
      eLpNorm (forwardField D Y) p (law D) ≤ 2 * forwardRowBudget D p f := by
  dsimp only
  apply memLp_forwardField_of_rows D p _ (forwardRowBudget D p f)
  intro k
  let Y := (forwardGradient D).range.topologicalClosure.starProjection
    (streamCurrentOne D (hf2.toLp f))
  have hlim := tendsto_forwardGradient_streamCorrectorOne D m hm hm0 (hf2.toLp f)
  have hrow : Tendsto (fun n =>
      forwardGradient D (streamCorrectorOne D 2 (m n) (hf2.toLp f)) k)
      atTop (𝓝 (Y k)) :=
    ((PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k :
      PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto Y).comp hlim
  apply memLp_of_tendsto_L2_uniform_eLpNorm p _ (forwardRowBudget_lt_top D p f) _ _ hrow
  intro n
  apply eLpNorm_forwardGradient_le D p _ _ _ k
  intro j
  exact eLpNorm_streamFaceOne_onL2 D p hp (hm n) f hf2 hfp j

/-- The second constant-vector source, on the same space and with the same
physical bound. -/
theorem memLp_projectedStreamTwo (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    let Y := (forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D (hf2.toLp f))
    MemLp (forwardField D Y) p (law D) ∧
      eLpNorm (forwardField D Y) p (law D) ≤ 2 * forwardRowBudget D p f := by
  dsimp only
  apply memLp_forwardField_of_rows D p _ (forwardRowBudget D p f)
  intro k
  let Y := (forwardGradient D).range.topologicalClosure.starProjection
    (streamCurrentTwo D (hf2.toLp f))
  have hlim := tendsto_forwardGradient_streamCorrectorTwo D m hm hm0 (hf2.toLp f)
  have hrow : Tendsto (fun n =>
      forwardGradient D (streamCorrectorTwo D 2 (m n) (hf2.toLp f)) k)
      atTop (𝓝 (Y k)) :=
    ((PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k :
      PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto Y).comp hlim
  apply memLp_of_tendsto_L2_uniform_eLpNorm p _ (forwardRowBudget_lt_top D p f) _ _ hrow
  intro n
  apply eLpNorm_forwardGradient_le D p _ _ _ k
  intro j
  exact eLpNorm_streamFaceTwo_onL2 D p hp (hm n) f hf2 hfp j

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CellProjectionLp
