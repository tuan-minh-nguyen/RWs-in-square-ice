import SquareIce.InfiniteVolume.PhaseSectorBridge

/-!
# Stationary face gradient on the checkerboard-phase space

We identify the positive discrete Laplacian with the product of the face
gradient and its adjoint, with the normalization of Section 4.1.
-/

open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open scoped BigOperators ENNReal InnerProduct ComplexConjugate

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

/-- The positive operator `D*D = 4I - T_e1 - T_-e1 - T_e2 - T_-e2` on augmented Lp. -/
noncomputable def phaseDirichlet (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (4 : ℂ) • ContinuousLinearMap.id ℂ _ -
    (translateLp D p (step 0)).toContinuousLinearMap -
    (translateLp D p (-step 0)).toContinuousLinearMap -
    (translateLp D p (step 1)).toContinuousLinearMap -
    (translateLp D p (-step 1)).toContinuousLinearMap

/-- `mu*I + D*D` on actual phase-augmented observables. -/
noncomputable def phaseMassiveOperator (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) :=
  (μ : ℂ) • ContinuousLinearMap.id ℂ _ + phaseDirichlet D p

lemma phaseTranslate_apply_neg (D : StationaryModel) (z : Lattice) (v : phaseH D) :
    phaseTranslate D z (phaseTranslate D (-z) v) = v := by
  change translateLp D 2 z (translateLp D 2 (-z) v) = v
  rw [← translateLp_add D 2 (-z) z v, neg_add_cancel, translateLp_zero]

lemma phaseTranslate_surjective (D : StationaryModel) (z : Lattice) :
    Function.Surjective (phaseTranslate D z) := by
  intro v
  exact ⟨phaseTranslate D (-z) v, phaseTranslate_apply_neg D z v⟩

/-- Augmented translation as a unitary on the genuine phase L2 space. -/
noncomputable def phaseTranslateUnitary (D : StationaryModel) (z : Lattice) :
    phaseH D ≃ₗᵢ[ℂ] phaseH D :=
  LinearIsometryEquiv.ofSurjective (translateLp D 2 z) (phaseTranslate_surjective D z)

@[simp] lemma adjoint_phaseTranslate (D : StationaryModel) (z : Lattice) :
    (phaseTranslate D z)† = phaseTranslate D (-z) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : phaseH D →L[ℂ] phaseH D => T v)
    (phaseTranslateUnitary D z).adjoint_eq_symm
  have hsymm : (phaseTranslateUnitary D z).symm v = phaseTranslate D (-z) v := by
    apply (phaseTranslateUnitary D z).injective
    rw [(phaseTranslateUnitary D z).apply_symm_apply]
    symm
    exact phaseTranslate_apply_neg D z v
  change ((phaseTranslate D z)†) v = phaseTranslate D (-z) v
  rw [← hsymm]
  exact h

lemma phaseTranslate_comp (D : StationaryModel) (z w : Lattice) :
    (phaseTranslate D z).comp (phaseTranslate D w) = phaseTranslate D (z + w) := by
  apply ContinuousLinearMap.ext
  intro v
  change translateLp D 2 z (translateLp D 2 w v) = translateLp D 2 (z + w) v
  rw [← translateLp_add D 2 w z v, add_comm]

@[simp] lemma phaseTranslate_zero_operator (D : StationaryModel) :
    phaseTranslate D 0 = ContinuousLinearMap.id ℂ (phaseH D) := by
  apply ContinuousLinearMap.ext
  intro v
  exact translateLp_zero D 2 v

/-- One augmented nearest-cell difference. -/
noncomputable def phaseDifference (D : StationaryModel) (z : Lattice) :
    phaseH D →L[ℂ] phaseH D := phaseTranslate D z - ContinuousLinearMap.id ℂ _

lemma adjoint_phaseDifference (D : StationaryModel) (z : Lattice) :
    (phaseDifference D z)† = phaseDifference D (-z) := by
  simp [phaseDifference, adjoint_phaseTranslate, ContinuousLinearMap.adjoint_id]

/-- The Gram operator used for the literal four-component phase face gradient. -/
noncomputable def phaseGram {D : StationaryModel} (L : phaseH D →L[ℂ] phaseH D) :
    phaseH D →L[ℂ] phaseH D := L†.comp L

lemma phaseGram_difference (D : StationaryModel) (z : Lattice) :
    phaseGram (phaseDifference D z) =
      (2 : ℂ) • ContinuousLinearMap.id ℂ (phaseH D) -
        phaseTranslate D z - phaseTranslate D (-z) := by
  unfold phaseGram
  rw [adjoint_phaseDifference]
  simp only [phaseDifference, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, phaseTranslate_comp]
  simp only [neg_add_cancel, phaseTranslate_zero_operator]
  module

lemma phaseGram_neg {D : StationaryModel} (L : phaseH D →L[ℂ] phaseH D) :
    phaseGram (-L) = phaseGram L := by
  unfold phaseGram
  simp

lemma phaseGram_real_smul {D : StationaryModel} (c : ℝ) (L : phaseH D →L[ℂ] phaseH D) :
    phaseGram ((c : ℂ) • L) = (((c * c : ℝ) : ℂ) • phaseGram L) := by
  unfold phaseGram
  rw [map_smulₛₗ]
  simp only [Complex.conj_ofReal, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul]
  rw [Complex.ofReal_mul]

lemma phaseGram_translate_difference (D : StationaryModel) (a z : Lattice) :
    phaseGram ((phaseTranslate D a).comp (phaseDifference D z)) =
      phaseGram (phaseDifference D z) := by
  unfold phaseGram
  rw [ContinuousLinearMap.adjoint_comp, adjoint_phaseTranslate, adjoint_phaseDifference]
  change ((phaseDifference D (-z)).comp
    ((phaseTranslate D (-a)).comp (phaseTranslate D a))).comp (phaseDifference D z) = _
  rw [phaseTranslate_comp, neg_add_cancel, phaseTranslate_zero_operator,
    ContinuousLinearMap.comp_id]

/-- The literal four-component face gradient on augmented L2. -/
noncomputable def phaseComponent (D : StationaryModel) : Fin 4 → phaseH D →L[ℂ] phaseH D :=
  ![((SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 0)),
    ((SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 0)).comp (phaseDifference D (step 1))),
    (-(SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 1)).comp (phaseDifference D (step 0))),
    (-(SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 1))]

/-- The actual face-gradient map taking values in the four-component L2 fibre. -/
noncomputable def phaseFaceMap (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (phaseComponent D))

@[simp] lemma phaseFaceMap_apply (D : StationaryModel) (v : phaseH D) (k : Fin 4) :
    phaseFaceMap D v k = phaseComponent D k v := rfl

lemma adjoint_phaseFaceMap (D : StationaryModel)
    (w : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    ((phaseFaceMap D)†) w = ∑ k, (((phaseComponent D k)†) (w k)) := by
  apply ext_inner_left ℂ
  intro v
  rw [(phaseFaceMap D).adjoint_inner_right, PiLp.inner_apply]
  simp only [phaseFaceMap_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(phaseComponent D k).adjoint_inner_right]

lemma phaseFaceMap_adjoint_comp (D : StationaryModel) :
    (phaseFaceMap D)†.comp (phaseFaceMap D) =
      ∑ k, phaseGram (phaseComponent D k) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [adjoint_phaseFaceMap]
  rfl

/-- Exact `D*D` normalization of the phase massive operator. -/
theorem phaseFaceMap_adjoint_comp_eq_phaseDirichlet (D : StationaryModel) :
    (phaseFaceMap D)†.comp (phaseFaceMap D) = phaseDirichlet D 2 := by
  rw [phaseFaceMap_adjoint_comp, Fin.sum_univ_four]
  change phaseGram ((SquareIce.Stream.faceScale : ℂ) • phaseDifference D (step 0)) +
    phaseGram ((SquareIce.Stream.faceScale : ℂ) •
      (phaseTranslate D (step 0)).comp (phaseDifference D (step 1))) +
    phaseGram ((-(SquareIce.Stream.faceScale : ℂ)) •
      (phaseTranslate D (step 1)).comp (phaseDifference D (step 0))) +
    phaseGram ((-(SquareIce.Stream.faceScale : ℂ)) • phaseDifference D (step 1)) = _
  simp only [neg_smul]
  simp_rw [phaseGram_neg, phaseGram_real_smul, phaseGram_translate_difference]
  rw [show ((SquareIce.Stream.faceScale * SquareIce.Stream.faceScale : ℝ) : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) from congrArg (fun r : ℝ => (r : ℂ))
        SquareIce.Stream.faceScale_sq]
  simp only [phaseGram_difference]
  unfold phaseDirichlet phaseTranslate
  module

/-- The diagonal difference `D_+`. -/
noncomputable def diagonalPlus (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  phaseTranslate D (step 0 + step 1) - ContinuousLinearMap.id ℂ _

/-- The diagonal difference `D_-`. -/
noncomputable def diagonalMinus (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  phaseTranslate D (step 1) - phaseTranslate D (step 0)

/-- The paper's scalar massive operator `mu*I + D^*D` on phase L2. -/
noncomputable def phaseFaceMassiveOperator (D : StationaryModel) (μ : ℝ) :
    phaseH D →L[ℂ] phaseH D :=
  (μ : ℂ) • ContinuousLinearMap.id ℂ _ + (phaseFaceMap D)†.comp (phaseFaceMap D)

lemma phaseFaceMassiveOperator_eq (D : StationaryModel) (μ : ℝ) :
    phaseFaceMassiveOperator D μ = phaseMassiveOperator D 2 μ := by
  rw [phaseFaceMassiveOperator, phaseMassiveOperator,
    phaseFaceMap_adjoint_comp_eq_phaseDirichlet]

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection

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

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent.O2ForwardProjection

noncomputable section

/-- The sum of the squared norms of the two projected physical currents. -/
def transverseEnergy (D : StationaryModel) (V : phaseH D) : ℝ :=
  ‖(forwardGradient D).range.topologicalClosure.starProjection (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection (streamCurrentTwo D V)‖ ^ 2

end
end SquareIce.Analysis.RealRadiusCutoffSpectral
