import SquareIce.Analysis.O2StrongProjection

/-!
# O2: the manuscript's forward gradient and constant-vector stream sources

The two forward differences, rather than the four oriented face components,
are the range used by the orthogonal projection in celprojection. Their
Gram operator is exactly the same scalar Dirichlet operator. We identify
both constant-vector stream sources and apply the strong limit theorem on
the actual augmented probability space.
Pending elaboration and the independent axiom audit.
-/

open scoped InnerProduct BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2StrongProjection

noncomputable section

/-- The two ordinary forward differences used in the stationary cell problem. -/
def forwardComponent (D : StationaryModel) : Fin 2 → phaseH D →L[ℂ] phaseH D :=
  ![phaseDifference D (step 0), phaseDifference D (step 1)]

def forwardGradient (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (forwardComponent D))

@[simp] lemma forwardGradient_apply (D : StationaryModel) (u : phaseH D) (k : Fin 2) :
    forwardGradient D u k = forwardComponent D k u := rfl

@[simp] lemma forwardGradient_zero (D : StationaryModel) (u : phaseH D) :
    forwardGradient D u 0 = phaseDifference D (step 0) u := rfl

@[simp] lemma forwardGradient_one (D : StationaryModel) (u : phaseH D) :
    forwardGradient D u 1 = phaseDifference D (step 1) u := rfl

/-- The adjoint is the sum of the two backward differences. -/
theorem adjoint_forwardGradient (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    (forwardGradient D).adjoint Y =
      phaseDifference D (-step 0) (Y 0) + phaseDifference D (-step 1) (Y 1) := by
  apply ext_inner_left ℂ
  intro v
  rw [(forwardGradient D).adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [forwardGradient_zero, forwardGradient_one, inner_add_right,
    ← adjoint_phaseDifference, ContinuousLinearMap.adjoint_inner_right]

/-- Exact normalization: the forward and four-face Gram operators agree. -/
theorem forwardGradient_adjoint_comp_eq_phaseDirichlet (D : StationaryModel) :
    (forwardGradient D).adjoint.comp (forwardGradient D) = phaseDirichlet D 2 := by
  have hg : (forwardGradient D).adjoint.comp (forwardGradient D) =
      phaseGram (phaseDifference D (step 0)) +
        phaseGram (phaseDifference D (step 1)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, adjoint_forwardGradient,
      forwardGradient_zero, forwardGradient_one, add_apply, phaseGram,
      adjoint_phaseDifference]
  rw [hg, phaseGram_difference, phaseGram_difference]
  unfold phaseDirichlet phaseTranslate
  module

/-- The actual first constant-vector stream current in celhodge. -/
def streamCurrentOne (D : StationaryModel) (ψ : phaseH D) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm
    ![0, ψ + phaseTranslate D (-step 0) ψ]

/-- The actual second constant-vector stream current in celhodge. -/
def streamCurrentTwo (D : StationaryModel) (ψ : phaseH D) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm
    ![-ψ - phaseTranslate D (-step 1) ψ, 0]

@[simp] lemma streamCurrentOne_zero (D : StationaryModel) (ψ : phaseH D) :
    streamCurrentOne D ψ 0 = 0 := rfl

@[simp] lemma streamCurrentOne_one (D : StationaryModel) (ψ : phaseH D) :
    streamCurrentOne D ψ 1 = ψ + phaseTranslate D (-step 0) ψ := rfl

@[simp] lemma streamCurrentTwo_zero (D : StationaryModel) (ψ : phaseH D) :
    streamCurrentTwo D ψ 0 = -ψ - phaseTranslate D (-step 1) ψ := rfl

@[simp] lemma streamCurrentTwo_one (D : StationaryModel) (ψ : phaseH D) :
    streamCurrentTwo D ψ 1 = 0 := rfl

/-- The first current has precisely the manuscript's first scalar forcing. -/
theorem adjoint_forwardGradient_streamCurrentOne (D : StationaryModel) (ψ : phaseH D) :
    (forwardGradient D).adjoint (streamCurrentOne D ψ) = phaseForcingOne D 2 ψ := by
  rw [adjoint_forwardGradient]
  simp only [streamCurrentOne_zero, streamCurrentOne_one, map_zero, zero_add,
    phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_add]
  have ht : phaseTranslate D (-step 1) (phaseTranslate D (-step 0) ψ) =
      phaseTranslate D (-(step 0 + step 1)) ψ := by
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp]
    rw [show -step 1 + -step 0 = -(step 0 + step 1) by abel]
  rw [ht]
  simp only [phaseForcingOne, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    phaseTranslate]
  abel

/-- The second current has precisely the manuscript's second scalar forcing. -/
theorem adjoint_forwardGradient_streamCurrentTwo (D : StationaryModel) (ψ : phaseH D) :
    (forwardGradient D).adjoint (streamCurrentTwo D ψ) = phaseForcingTwo D 2 ψ := by
  rw [adjoint_forwardGradient]
  simp only [streamCurrentTwo_zero, streamCurrentTwo_one, map_zero, add_zero,
    phaseDifference, sub_apply, ContinuousLinearMap.id_apply, map_sub, map_neg]
  have ht : phaseTranslate D (-step 0) (phaseTranslate D (-step 1) ψ) =
      phaseTranslate D (-(step 0 + step 1)) ψ := by
    rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp]
    rw [show -step 0 + -step 1 = -(step 0 + step 1) by abel]
  rw [ht]
  simp only [phaseForcingTwo, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    phaseTranslate]
  abel

/-- The first limit in celprojection, in the actual complex L2 forward space. -/
theorem tendsto_forwardGradient_projection (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    Tendsto (fun n => forwardGradient D
      (walkResolvent D 2 (m n) ((forwardGradient D).adjoint Y))) atTop
      (𝓝 ((forwardGradient D).range.topologicalClosure.starProjection Y)) := by
  apply tendsto_normalEquation_projection (forwardGradient D) m (fun n => (hm n).le) hm0
  intro n
  have h := phaseMassiveOperator_walkResolvent_apply D 2 (hm n) ((forwardGradient D).adjoint Y)
  rw [phaseMassiveOperator, ← forwardGradient_adjoint_comp_eq_phaseDirichlet D] at h
  change (m n : ℂ) • walkResolvent D 2 (m n) ((forwardGradient D).adjoint Y) +
    (forwardGradient D).adjoint
      (forwardGradient D (walkResolvent D 2 (m n) ((forwardGradient D).adjoint Y))) =
    (forwardGradient D).adjoint Y at h
  rw [add_comm]
  exact h

/-- The projection of the first actual stream current is the limit of the
forward gradients of the first actual scalar corrector. -/
theorem tendsto_forwardGradient_streamCorrectorOne (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    Tendsto (fun n => forwardGradient D (streamCorrectorOne D 2 (m n) ψ)) atTop
      (𝓝 ((forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D ψ))) := by
  simpa only [adjoint_forwardGradient_streamCurrentOne, streamCorrectorOne,
    ContinuousLinearMap.comp_apply] using
    tendsto_forwardGradient_projection D m hm hm0 (streamCurrentOne D ψ)

/-- The corresponding convergence for the second actual stream current. -/
theorem tendsto_forwardGradient_streamCorrectorTwo (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    Tendsto (fun n => forwardGradient D (streamCorrectorTwo D 2 (m n) ψ)) atTop
      (𝓝 ((forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D ψ))) := by
  simpa only [adjoint_forwardGradient_streamCurrentTwo, streamCorrectorTwo,
    ContinuousLinearMap.comp_apply] using
    tendsto_forwardGradient_projection D m hm hm0 (streamCurrentTwo D ψ)

/-- The exact relation to the two unshifted rows of the four-face map. -/
theorem phaseFace_zero_eq_forwardGradient (D : StationaryModel) (u : phaseH D) :
    phaseFaceMap D u 0 = (SquareIce.Stream.faceScale : ℂ) • forwardGradient D u 0 := rfl

theorem phaseFace_three_eq_forwardGradient (D : StationaryModel) (u : phaseH D) :
    phaseFaceMap D u 3 = -(SquareIce.Stream.faceScale : ℂ) • forwardGradient D u 1 := rfl

/-- The exact two-direction trace of the limiting stream response is the
sum of the two squared projection norms in celmult. No symmetry premise
is used here; the square-symmetry step is a separate obligation. -/
theorem tendsto_streamProjectionEnergy_trace (D : StationaryModel)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (ψ : phaseH D) :
    Tendsto (fun n =>
      re ⟪phaseForcingOne D 2 ψ, streamCorrectorOne D 2 (m n) ψ⟫_ℂ +
      re ⟪phaseForcingTwo D 2 ψ, streamCorrectorTwo D 2 (m n) ψ⟫_ℂ) atTop
      (𝓝 (‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D ψ)‖ ^ 2 +
        ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D ψ)‖ ^ 2)) := by
  have h₁ := tendsto_projectionEnergy_of_tendsto_fittedValue
    (forwardGradient D) (fun n => streamCorrectorOne D 2 (m n) ψ)
    (streamCurrentOne D ψ) (tendsto_forwardGradient_streamCorrectorOne D m hm hm0 ψ)
  have h₂ := tendsto_projectionEnergy_of_tendsto_fittedValue
    (forwardGradient D) (fun n => streamCorrectorTwo D 2 (m n) ψ)
    (streamCurrentTwo D ψ) (tendsto_forwardGradient_streamCorrectorTwo D m hm hm0 ψ)
  simpa only [adjoint_forwardGradient_streamCurrentOne,
    adjoint_forwardGradient_streamCurrentTwo] using h₁.add h₂


end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
