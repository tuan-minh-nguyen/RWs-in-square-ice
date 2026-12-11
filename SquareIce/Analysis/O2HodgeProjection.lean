import SquareIce.Analysis.O2ForwardProjection
import SquareIce.InfiniteVolume.AugmentedResolventDefect

/-!
# O2: forward gradient and backward discrete curl

The curl is the literal curl in the stationary comparison argument, with
backward shifts. The finite-mass Hodge identity retains the invariant part
of the datum through the term involving the massive resolvent. The
complementary projection limit is stated with that term tending to zero;
this premise must still be proved for the manuscript's cut-off stream.
Pending elaboration and axiom audit.
-/

open scoped InnerProduct BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.O2StrongProjection
open SquareIce.MassiveHeat

noncomputable section

/-- The manuscript's discrete curl, with the two backward differences. -/
def curlComponent (D : StationaryModel) : Fin 2 → phaseH D →L[ℂ] phaseH D :=
  ![-phaseDifference D (-step 1), phaseDifference D (-step 0)]

def curlGradient (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (curlComponent D))

@[simp] lemma curlGradient_zero (D : StationaryModel) (u : phaseH D) :
    curlGradient D u 0 = -phaseDifference D (-step 1) u := rfl

@[simp] lemma curlGradient_one (D : StationaryModel) (u : phaseH D) :
    curlGradient D u 1 = phaseDifference D (-step 0) u := rfl

theorem adjoint_curlGradient (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    (curlGradient D).adjoint Y =
      -phaseDifference D (step 1) (Y 0) + phaseDifference D (step 0) (Y 1) := by
  apply ext_inner_left ℂ
  intro v
  rw [(curlGradient D).adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [curlGradient_zero, curlGradient_one, inner_add_right, inner_neg_left,
    inner_neg_right]
  have h1 : (phaseDifference D (-step 1)).adjoint = phaseDifference D (step 1) := by
    simpa only [neg_neg] using adjoint_phaseDifference D (-step 1)
  have h0 : (phaseDifference D (-step 0)).adjoint = phaseDifference D (step 0) := by
    simpa only [neg_neg] using adjoint_phaseDifference D (-step 0)
  rw [← h1, ← h0]
  simp only [ContinuousLinearMap.adjoint_inner_right]

/-- The first constant-vector current has the exact centred curl source. -/
theorem adjoint_curlGradient_streamCurrentOne (D : StationaryModel) (ψ : phaseH D) :
    (curlGradient D).adjoint (streamCurrentOne D ψ) =
      phaseTranslate D (step 0) ψ - phaseTranslate D (-step 0) ψ := by
  rw [adjoint_curlGradient]
  simp only [streamCurrentOne_zero, streamCurrentOne_one, map_zero, neg_zero,
    zero_add, phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_add]
  have h : phaseTranslate D (step 0) (phaseTranslate D (-step 0) ψ) = ψ := by
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp, add_neg_cancel,
      phaseTranslate_zero_operator, ContinuousLinearMap.id_apply]
  rw [h]
  abel

/-- The second constant-vector current has the exact centred curl source. -/
theorem adjoint_curlGradient_streamCurrentTwo (D : StationaryModel) (ψ : phaseH D) :
    (curlGradient D).adjoint (streamCurrentTwo D ψ) =
      phaseTranslate D (step 1) ψ - phaseTranslate D (-step 1) ψ := by
  rw [adjoint_curlGradient]
  simp only [streamCurrentTwo_zero, streamCurrentTwo_one, map_zero, add_zero,
    phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_sub, map_neg]
  have h : phaseTranslate D (step 1) (phaseTranslate D (-step 1) ψ) = ψ := by
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp, add_neg_cancel,
      phaseTranslate_zero_operator, ContinuousLinearMap.id_apply]
  rw [h]
  abel

/-- The original augmented translations commute, hence so do all differences. -/
lemma phaseDifference_comp_comm (D : StationaryModel) (a b : Lattice) :
    (phaseDifference D a).comp (phaseDifference D b) =
      (phaseDifference D b).comp (phaseDifference D a) := by
  simp only [phaseDifference, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, phaseTranslate_comp]
  rw [add_comm a b]
  abel

lemma phaseDifference_apply_comm (D : StationaryModel) (a b : Lattice) (u : phaseH D) :
    phaseDifference D a (phaseDifference D b u) =
      phaseDifference D b (phaseDifference D a u) :=
  congrArg (fun L : phaseH D →L[ℂ] phaseH D => L u)
    (phaseDifference_comp_comm D a b)

/-- The curl is solenoidal on the actual stationary action. -/
theorem adjoint_forwardGradient_curlGradient (D : StationaryModel) (u : phaseH D) :
    (forwardGradient D).adjoint (curlGradient D u) = 0 := by
  simp only [adjoint_forwardGradient, curlGradient_zero, curlGradient_one, map_neg]
  rw [phaseDifference_apply_comm D (-step 0) (-step 1)]
  exact neg_add_cancel _

/-- The curl Gram operator has precisely the same normalization as the
forward gradient Gram operator. -/
theorem curlGradient_adjoint_comp_eq_phaseDirichlet (D : StationaryModel) :
    (curlGradient D).adjoint.comp (curlGradient D) = phaseDirichlet D 2 := by
  have hg : (curlGradient D).adjoint.comp (curlGradient D) =
      phaseGram (phaseDifference D (-step 1)) +
        phaseGram (phaseDifference D (-step 0)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, adjoint_curlGradient,
      curlGradient_zero, curlGradient_one, map_neg, neg_neg, add_apply,
      phaseGram, adjoint_phaseDifference]
  rw [hg, phaseGram_difference, phaseGram_difference]
  simp only [neg_neg]
  unfold phaseDirichlet phaseTranslate
  module

lemma phaseDirichlet_eq_difference_sum (D : StationaryModel) (u : phaseH D) :
    phaseDirichlet D 2 u =
      phaseDifference D (step 0) (phaseDifference D (-step 0) u) +
      phaseDifference D (step 1) (phaseDifference D (-step 1) u) := by
  have h := congrArg (fun L : phaseH D →L[ℂ] phaseH D => L u)
    (forwardGradient_adjoint_comp_eq_phaseDirichlet D)
  simp only [ContinuousLinearMap.comp_apply, adjoint_forwardGradient,
    forwardGradient_zero, forwardGradient_one] at h
  rw [phaseDifference_apply_comm D (-step 0) (step 0),
    phaseDifference_apply_comm D (-step 1) (step 1)] at h
  exact h.symm

/-- The exact componentwise stationary Hodge identity (celhodge). -/
theorem hodge_identity (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (k : Fin 2) :
    (forwardGradient D ((forwardGradient D).adjoint Y) +
      curlGradient D ((curlGradient D).adjoint Y)) k = phaseDirichlet D 2 (Y k) := by
  fin_cases k
  · change (forwardGradient D ((forwardGradient D).adjoint Y) +
        curlGradient D ((curlGradient D).adjoint Y)) 0 = phaseDirichlet D 2 (Y 0)
    rw [PiLp.add_apply, forwardGradient_zero, curlGradient_zero,
      adjoint_forwardGradient, adjoint_curlGradient]
    simp only [map_add,map_neg,neg_add,neg_neg]
    rw [phaseDifference_apply_comm D (step 0) (-step 1),
      phaseDifference_apply_comm D (-step 1) (step 1),
      phaseDirichlet_eq_difference_sum]
    abel
  · change (forwardGradient D ((forwardGradient D).adjoint Y) +
        curlGradient D ((curlGradient D).adjoint Y)) 1 = phaseDirichlet D 2 (Y 1)
    rw [PiLp.add_apply, forwardGradient_one, curlGradient_one,
      adjoint_forwardGradient, adjoint_curlGradient]
    simp only [map_add,map_neg]
    rw [phaseDifference_apply_comm D (step 1) (-step 0),
      phaseDifference_apply_comm D (-step 0) (step 0),
      phaseDirichlet_eq_difference_sum]
    abel

/-- The genuine resolvent commutes with every augmented difference. -/
lemma phaseDifference_walkResolvent_comm (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (a : Lattice) (u : phaseH D) :
    phaseDifference D a (walkResolvent D 2 μ u) =
      walkResolvent D 2 μ (phaseDifference D a u) := by
  have h := congrArg (fun L : phaseH D →L[ℂ] phaseH D => L u)
    (convolutionOperator_comp_translate_comm D 2 a (summable_complexWalkKernel hμ))
  change walkResolvent D 2 μ (phaseTranslate D a u) =
    phaseTranslate D a (walkResolvent D 2 μ u) at h
  simp only [phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_sub]
  rw [h]

/-- The finite-mass Hodge decomposition has an exact residual, and does
not assert that the residual vanishes on invariant observables. -/
theorem massive_hodge_identity (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (k : Fin 2) :
    (forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y)) +
      curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))) k =
      Y k - (μ : ℂ) • walkResolvent D 2 μ (Y k) := by
  have he : walkResolvent D 2 μ (phaseDirichlet D 2 (Y k)) =
      Y k - (μ : ℂ) • walkResolvent D 2 μ (Y k) := by
    have h := walkResolvent_phaseMassiveOperator_apply D 2 hμ (Y k)
    simp only [phaseMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul] at h
    exact eq_sub_of_add_eq (by simpa only [add_comm] using h)
  rw [← he, ← hodge_identity D Y k]
  fin_cases k
  · change (forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y)) +
        curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))) 0 =
      walkResolvent D 2 μ ((forwardGradient D ((forwardGradient D).adjoint Y) +
        curlGradient D ((curlGradient D).adjoint Y)) 0)
    simp only [PiLp.add_apply, forwardGradient_zero, curlGradient_zero,
      map_add, map_neg, phaseDifference_walkResolvent_comm D hμ]
  · change (forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y)) +
        curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))) 1 =
      walkResolvent D 2 μ ((forwardGradient D ((forwardGradient D).adjoint Y) +
        curlGradient D ((curlGradient D).adjoint Y)) 1)
    simp only [PiLp.add_apply, forwardGradient_one, curlGradient_one,
      map_add, phaseDifference_walkResolvent_comm D hμ]

/-- Strong convergence of the massive curl projection onto its closed
range, without a spectral assumption. -/
theorem tendsto_curlGradient_projection (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    Tendsto (fun n => curlGradient D
      (walkResolvent D 2 (m n) ((curlGradient D).adjoint Y))) atTop
      (𝓝 ((curlGradient D).range.topologicalClosure.starProjection Y)) := by
  apply tendsto_normalEquation_projection (curlGradient D) m (fun n => (hm n).le) hm0
  intro n
  have h := phaseMassiveOperator_walkResolvent_apply D 2 (hm n) ((curlGradient D).adjoint Y)
  rw [phaseMassiveOperator, ← curlGradient_adjoint_comp_eq_phaseDirichlet D] at h
  change (m n : ℂ) • walkResolvent D 2 (m n) ((curlGradient D).adjoint Y) +
    (curlGradient D).adjoint
      (curlGradient D (walkResolvent D 2 (m n) ((curlGradient D).adjoint Y))) =
    (curlGradient D).adjoint Y at h
  rw [add_comm]
  exact h

/-- The complementary limit in celprojection, row by row. The vanishing
mass term is precisely the hypothesis to be supplied by celdensity for
the actual cut-off stream. -/
theorem tendsto_curlGradient_complement_row (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (k : Fin 2)
    (hzero : Tendsto (fun n => (m n : ℂ) • walkResolvent D 2 (m n) (Y k))
      atTop (𝓝 0)) :
    Tendsto (fun n => curlGradient D
      (walkResolvent D 2 (m n) ((curlGradient D).adjoint Y)) k) atTop
      (𝓝 (Y k - ((forwardGradient D).range.topologicalClosure.starProjection Y) k)) := by
  have hforward := tendsto_forwardGradient_projection D m hm hm0 Y
  have hrow := ((PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k :
    PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp hforward
  change Tendsto (fun n => forwardGradient D
    (walkResolvent D 2 (m n) ((forwardGradient D).adjoint Y)) k) atTop
    (𝓝 (((forwardGradient D).range.topologicalClosure.starProjection Y) k)) at hrow
  have hc : Tendsto (fun _ : ℕ => Y k) atTop (𝓝 (Y k)) := tendsto_const_nhds
  have hlim := (hc.sub hzero).sub hrow
  have he (n : ℕ) :
      curlGradient D (walkResolvent D 2 (m n) ((curlGradient D).adjoint Y)) k =
        Y k - (m n : ℂ) • walkResolvent D 2 (m n) (Y k) -
          forwardGradient D (walkResolvent D 2 (m n) ((forwardGradient D).adjoint Y)) k := by
    have h := massive_hodge_identity D (hm n) Y k
    rw [PiLp.add_apply] at h
    rw [← h]
    abel
  rw [sub_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun n => (he n).symm)

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
