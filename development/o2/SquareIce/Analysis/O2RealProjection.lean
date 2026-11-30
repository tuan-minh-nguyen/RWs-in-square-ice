import SquareIce.Analysis.O2GeneralVectorProjection
import Mathlib.MeasureTheory.Function.L2Space

/-!
# O2: real Hilbert space identification

Use the actual real and complex L2 spaces of the augmented probability law.
The real part of the complex projection of a real field is its real
orthogonal projection. This follows from the two range intertwinings and
the exact real-part inner product identity. Pending elaboration and audit.
-/

open scoped BigOperators ENNReal NNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2RealProjection

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection

noncomputable section

abbrev RealH (D : StationaryModel) := Lp ℝ 2 (law D)

def realPart (D : StationaryModel) : phaseH D →L[ℝ] RealH D :=
  Complex.reCLM.compLpL 2 (law D)

def complexify (D : StationaryModel) : RealH D →L[ℝ] phaseH D :=
  Complex.ofRealCLM.compLpL 2 (law D)

theorem realPart_ae (D : StationaryModel) (v : phaseH D) :
    (realPart D v : Ω → ℝ) =ᵐ[law D] fun ω => (v ω).re :=
  Complex.reCLM.coeFn_compLpL v

theorem complexify_ae (D : StationaryModel) (v : RealH D) :
    (complexify D v : Ω → ℂ) =ᵐ[law D] fun ω => (v ω : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL v

@[simp] theorem realPart_complexify (D : StationaryModel) (v : RealH D) :
    realPart D (complexify D v) = v := by
  apply Lp.ext
  filter_upwards [realPart_ae D (complexify D v), complexify_ae D v] with ω h₁ h₂
  rw [h₁, h₂, Complex.ofReal_re]

def realTranslate (D : StationaryModel) (z : Lattice) : RealH D →L[ℝ] RealH D :=
  (Lp.compMeasurePreservingₗᵢ ℝ (augTranslate z)
    (measurePreserving_augTranslate D z)).toContinuousLinearMap

lemma realTranslate_ae (D : StationaryModel) (z : Lattice) (v : RealH D) :
    (realTranslate D z v : Ω → ℝ) =ᵐ[law D] fun ω => v (augTranslate z ω) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_augTranslate D z)

theorem realPart_translate (D : StationaryModel) (z : Lattice) (v : phaseH D) :
    realPart D (phaseTranslate D z v) = realTranslate D z (realPart D v) := by
  apply Lp.ext
  filter_upwards [realPart_ae D (phaseTranslate D z v), coeFn_translateLp D 2 z v,
    realTranslate_ae D z (realPart D v),
    ae_comp (measurePreserving_augTranslate D z) (realPart_ae D v)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

theorem complexify_translate (D : StationaryModel) (z : Lattice) (v : RealH D) :
    complexify D (realTranslate D z v) = phaseTranslate D z (complexify D v) := by
  apply Lp.ext
  filter_upwards [complexify_ae D (realTranslate D z v), realTranslate_ae D z v,
    coeFn_translateLp D 2 z (complexify D v),
    ae_comp (measurePreserving_augTranslate D z) (complexify_ae D v)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

def realGradient (D : StationaryModel) :
    RealH D →L[ℝ] PiLp 2 (fun _ : Fin 2 => RealH D) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => RealH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun k : Fin 2 =>
      realTranslate D (step k) - ContinuousLinearMap.id ℝ _))

def realPartField (D : StationaryModel) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℝ] PiLp 2 (fun _ : Fin 2 => RealH D) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => RealH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun k : Fin 2 =>
      (realPart D).comp (PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k)))

def complexifyField (D : StationaryModel) :
    PiLp 2 (fun _ : Fin 2 => RealH D) →L[ℝ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun k : Fin 2 =>
      (complexify D).comp (PiLp.proj 2 (fun _ : Fin 2 => RealH D) k)))

@[simp] lemma realGradient_apply (D : StationaryModel) (v : RealH D) (k : Fin 2) :
    realGradient D v k = realTranslate D (step k) v - v := rfl

@[simp] lemma realPartField_apply (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (k : Fin 2) :
    realPartField D Y k = realPart D (Y k) := rfl

@[simp] lemma complexifyField_apply (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => RealH D)) (k : Fin 2) :
    complexifyField D Y k = complexify D (Y k) := rfl

@[simp] theorem realPartField_complexifyField (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => RealH D)) :
    realPartField D (complexifyField D Y) = Y := by
  apply PiLp.ext
  intro k
  simp only [realPartField_apply, complexifyField_apply, realPart_complexify]

theorem realPartField_forwardGradient (D : StationaryModel) (v : phaseH D) :
    realPartField D (forwardGradient D v) = realGradient D (realPart D v) := by
  apply PiLp.ext
  intro k
  fin_cases k <;>
    simp only [realPartField_apply, forwardGradient_zero, forwardGradient_one,
      phaseDifference, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, realPart_translate, realGradient_apply]

theorem complexifyField_realGradient (D : StationaryModel) (v : RealH D) :
    complexifyField D (realGradient D v) = forwardGradient D (complexify D v) := by
  apply PiLp.ext
  intro k
  fin_cases k <;>
    simp only [complexifyField_apply, realGradient_apply, map_sub, complexify_translate,
      forwardGradient_zero, forwardGradient_one, phaseDifference, sub_apply,
      ContinuousLinearMap.id_apply]

/-- The real part map is adjoint, in the real inner products, to complexification. -/
theorem inner_realPart_eq_re_inner (D : StationaryModel) (u : phaseH D) (v : RealH D) :
    ⟪realPart D u, v⟫_ℝ = re ⟪u, complexify D v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner u (complexify D v))]
  apply integral_congr_ae
  filter_upwards [realPart_ae D u, complexify_ae D v] with ω h₁ h₂
  rw [h₁, h₂]
  simp [RCLike.inner_apply, mul_comm]

theorem inner_realPartField_eq_re_inner (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (Z : PiLp 2 (fun _ : Fin 2 => RealH D)) :
    ⟪realPartField D Y, Z⟫_ℝ = re ⟪Y, complexifyField D Z⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [realPartField_apply, complexifyField_apply, inner_realPart_eq_re_inner, map_add]

/-- Both maps preserve the respective closed gradient ranges. -/
theorem realPartField_mem_closedRange (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hY : Y ∈ (forwardGradient D).range.topologicalClosure) :
    realPartField D Y ∈ (realGradient D).range.topologicalClosure := by
  apply (closure_minimal (s := Set.range (forwardGradient D))
    (t := realPartField D ⁻¹' ((realGradient D).range.topologicalClosure : Set _))
    ?_ ((realGradient D).range.isClosed_topologicalClosure.preimage
      (realPartField D).continuous)) hY
  rintro _ ⟨v, rfl⟩
  exact (realGradient D).range.le_topologicalClosure
    ⟨realPart D v, (realPartField_forwardGradient D v).symm⟩

theorem complexifyField_mem_closedRange (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => RealH D))
    (hY : Y ∈ (realGradient D).range.topologicalClosure) :
    complexifyField D Y ∈ (forwardGradient D).range.topologicalClosure := by
  apply (closure_minimal (s := Set.range (realGradient D))
    (t := complexifyField D ⁻¹' ((forwardGradient D).range.topologicalClosure : Set _))
    ?_ ((forwardGradient D).range.isClosed_topologicalClosure.preimage
      (complexifyField D).continuous)) hY
  rintro _ ⟨v, rfl⟩
  exact (forwardGradient D).range.le_topologicalClosure
    ⟨complexify D v, (complexifyField_realGradient D v).symm⟩

/-- The actual real orthogonal projection is the real part of the complex
orthogonal projection of the embedded real field. -/
theorem realProjection_eq_realPart_complexProjection (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => RealH D)) :
    (realGradient D).range.topologicalClosure.starProjection Y =
      realPartField D ((forwardGradient D).range.topologicalClosure.starProjection
        (complexifyField D Y)) := by
  let K := (forwardGradient D).range.topologicalClosure
  let B := K.starProjection (complexifyField D Y)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact realPartField_mem_closedRange D B (K.starProjection_apply_mem _)
  · intro Z hZ
    have hz : complexifyField D Z ∈ K := complexifyField_mem_closedRange D Z hZ
    have h := K.starProjection_inner_eq_zero (complexifyField D Y) _ hz
    have he : Y - realPartField D B =
        realPartField D (complexifyField D Y - B) := by
      rw [map_sub, realPartField_complexifyField]
    rw [he, inner_realPartField_eq_re_inner, h]
    simp

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2RealProjection
