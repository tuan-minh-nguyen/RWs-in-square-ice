/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.JointCorrectedRightContinuity

set_option maxHeartbeats 800000

/-!
# Finite-dimensional L2 right-continuity of the corrected vector
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.ContinuousCorrectedRightContinuity

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

private lemma piLp_norm_le_sum_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℂ (β i)]
    (x : PiLp p β) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  have hx : x = ∑ i, PiLp.single p i (x i) := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, PiLp.single p i (x i)‖ := congrArg norm hx
    _ ≤ ∑ i, ‖PiLp.single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp

private lemma euclidean_norm_le_sum_abs_re_add_abs_im
    (x : EuclideanSpace ℂ Axis) :
    ‖x‖ ≤ ∑ i, (|(x i).re| + |(x i).im|) := by
  exact (piLp_norm_le_sum_norm x).trans
    (Finset.sum_le_sum fun _ _ => Complex.norm_le_abs_re_add_abs_im _)

/-- Actual joint corrected-vector increment: right-continuity in L2. -/
theorem tendsto_eLpNorm_two_realizedCorrectedVectorIncrement_right
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    Tendsto (fun r => eLpNorm
      (realizedCorrectedVectorIncrement F ω start s (s + r) -
       realizedCorrectedVectorIncrement F ω start s (s + t))
      2 (independentQuenchedLaw ω start)) (𝓝[>] t) (𝓝 0) := by
  let P := independentQuenchedLaw ω start
  let D : ℝ≥0 → QuenchedSpace → EuclideanSpace ℂ Axis := fun r =>
    realizedCorrectedVectorIncrement F ω start s (s + r) -
      realizedCorrectedVectorIncrement F ω start s (s + t)
  let B : ℝ≥0 → ℝ≥0∞ := fun r => ∑ i : Axis,
    (eLpNorm (fun z => (D r z i).re) 2 P +
     eLpNorm (fun z => (D r z i).im) 2 P)
  have hDmeas (r : ℝ≥0) : Measurable (D r) := by
    exact ((measurable_realizedCorrectedVectorProcess F ω start (s + r)).sub
      (measurable_realizedCorrectedVectorProcess F ω start s)).sub
      ((measurable_realizedCorrectedVectorProcess F ω start (s + t)).sub
        (measurable_realizedCorrectedVectorProcess F ω start s))
  have hre_meas (r : ℝ≥0) (i : Axis) :
      AEStronglyMeasurable (fun z => (D r z i).re) P := by
    have hcoord : Measurable (fun z => D r z i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.measurable.comp (hDmeas r)
    exact (Complex.measurable_re.comp hcoord).aestronglyMeasurable
  have him_meas (r : ℝ≥0) (i : Axis) :
      AEStronglyMeasurable (fun z => (D r z i).im) P := by
    have hcoord : Measurable (fun z => D r z i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.measurable.comp (hDmeas r)
    exact (Complex.measurable_im.comp hcoord).aestronglyMeasurable
  have hbound (r : ℝ≥0) : eLpNorm (D r) 2 P ≤ B r := by
    calc
      eLpNorm (D r) 2 P ≤ eLpNorm
          (fun z => ∑ i, (‖(D r z i).re‖ + ‖(D r z i).im‖)) 2 P :=
        eLpNorm_mono_real fun z => by
          simpa only [Real.norm_eq_abs] using
            euclidean_norm_le_sum_abs_re_add_abs_im (D r z)
      _ = eLpNorm (∑ i : Axis,
          ((fun z => ‖(D r z i).re‖) + (fun z => ‖(D r z i).im‖))) 2 P := by
        congr 1
      _ ≤ ∑ i : Axis, eLpNorm
          ((fun z => ‖(D r z i).re‖) + (fun z => ‖(D r z i).im‖)) 2 P := by
        apply eLpNorm_sum_le _ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        intro i _
        exact ((hre_meas r i).norm.add (him_meas r i).norm)
      _ ≤ ∑ i : Axis,
          (eLpNorm (fun z => ‖(D r z i).re‖) 2 P +
           eLpNorm (fun z => ‖(D r z i).im‖) 2 P) := by
        apply Finset.sum_le_sum
        intro i _
        exact eLpNorm_add_le (hre_meas r i).norm (him_meas r i).norm
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = B r := by simp only [eLpNorm_norm, B]
  have hre (i : Axis) :
      Tendsto (fun r => eLpNorm (fun z => (D r z i).re) 2 P) (𝓝[>] t) (𝓝 0) := by
    change Tendsto (fun r => eLpNorm
      ((fun z => (realizedCorrectedVectorIncrement F ω start s (s + r) z i).re) -
       (fun z => (realizedCorrectedVectorIncrement F ω start s (s + t) z i).re))
      2 P) (𝓝[>] t) (𝓝 0)
    simpa only [P, inv_one, one_smul, Complex.reCLM_apply] using
      (tendsto_eLpNorm_two_realObservation_right 1 Complex.reCLM i F ω start s t)
  have him (i : Axis) :
      Tendsto (fun r => eLpNorm (fun z => (D r z i).im) 2 P) (𝓝[>] t) (𝓝 0) := by
    change Tendsto (fun r => eLpNorm
      ((fun z => (realizedCorrectedVectorIncrement F ω start s (s + r) z i).im) -
       (fun z => (realizedCorrectedVectorIncrement F ω start s (s + t) z i).im))
      2 P) (𝓝[>] t) (𝓝 0)
    simpa only [P, inv_one, one_smul, Complex.imCLM_apply] using
      (tendsto_eLpNorm_two_realObservation_right 1 Complex.imCLM i F ω start s t)
  have hB : Tendsto B (𝓝[>] t) (𝓝 0) := by
    have hsum : Tendsto (fun r => ∑ i : Axis,
        (eLpNorm (fun z => (D r z i).re) 2 P +
         eLpNorm (fun z => (D r z i).im) 2 P)) (𝓝[>] t)
        (𝓝 (∑ _i : Axis, (0 : ℝ≥0∞))) := by
      apply tendsto_finsetSum
        (f := fun (i : Axis) (r : ℝ≥0) =>
          eLpNorm (fun z => (D r z i).re) 2 P +
          eLpNorm (fun z => (D r z i).im) 2 P)
        (a := fun _ : Axis => (0 : ℝ≥0∞)) (Finset.univ : Finset Axis)
      intro i _
      simpa using (hre i).add (him i)
    simpa only [B, Finset.sum_const_zero] using hsum
  change Tendsto (fun r => eLpNorm (D r) 2 P) (𝓝[>] t) (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun _ => bot_le) hbound

/-- The full corrected vector process, rather than one scalar observation of
an increment, has an L2 right-limit at every time. -/
theorem tendsto_eLpNorm_two_realizedCorrectedVectorProcess_right
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    Tendsto (fun r => eLpNorm
      (realizedCorrectedVectorProcess F ω start r -
       realizedCorrectedVectorProcess F ω start t)
      2 (independentQuenchedLaw ω start)) (𝓝[>] t) (𝓝 0) := by
  apply (tendsto_eLpNorm_two_realizedCorrectedVectorIncrement_right
    F ω start 0 t).congr'
  filter_upwards with r
  congr 1
  funext z
  simp [realizedCorrectedVectorIncrement]

end

end SquareIce.FullPlaneWalk.ContinuousCorrectedRightContinuity
