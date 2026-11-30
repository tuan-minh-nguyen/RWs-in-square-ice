import SquareIce.Analysis.O2CorrectorExponentCompatibility
import SquareIce.InfiniteVolume.AugmentedResolventDefect

/-!
# O2: the estimates on the L2-defined massive correctors

The scalar estimates and the two face-gradient estimates are transported
to the same L2-defined correctors on the manuscript's intersection of spaces.
All norms of the output are taken at the requested exponent on the original
augmented probability space. The massive equation identifies the corrector
uniquely. Pending elaboration and audit on the isolated O2 branch.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.MassiveHeat

noncomputable section

/-- Positive mass makes the precise paper operator injective. -/
theorem phaseFaceMassiveOperator_injective_of_pos (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) :
    Function.Injective (phaseFaceMassiveOperator D μ) := by
  intro u v h
  rw [phaseFaceMassiveOperator_eq] at h
  calc
    u = walkResolvent D 2 μ (phaseMassiveOperator D 2 μ u) :=
      (walkResolvent_phaseMassiveOperator_apply D 2 hμ u).symm
    _ = walkResolvent D 2 μ (phaseMassiveOperator D 2 μ v) := by rw [h]
    _ = v := walkResolvent_phaseMassiveOperator_apply D 2 hμ v

/-- Identification by the actual first massive source equation. -/
theorem eq_streamCorrectorOne_of_equation (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ u : phaseH D)
    (hu : phaseFaceMassiveOperator D μ u = phaseForcingOne D 2 ψ) :
    u = streamCorrectorOne D 2 μ ψ :=
  phaseFaceMassiveOperator_injective_of_pos D hμ
    (hu.trans (phaseFaceMassiveOperator_streamCorrectorOne D hμ ψ).symm)

/-- Identification by the actual second massive source equation. -/
theorem eq_streamCorrectorTwo_of_equation (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ u : phaseH D)
    (hu : phaseFaceMassiveOperator D μ u = phaseForcingTwo D 2 ψ) :
    u = streamCorrectorTwo D 2 μ ψ :=
  phaseFaceMassiveOperator_injective_of_pos D hμ
    (hu.trans (phaseFaceMassiveOperator_streamCorrectorTwo D hμ ψ).symm)

/-- Equality of all four components on a common full-measure set implies
equality of the physical pointwise length, even at different exponents. -/
theorem faceLength_ae_eq_of_rows (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)))
    (w : PiLp q (fun _ : Fin 4 => Lp ℂ q (law D)))
    (h : ∀ k : Fin 4, (v k : Ω → ℂ) =ᵐ[law D] (w k : Ω → ℂ)) :
    faceLength D p v =ᵐ[law D] faceLength D q w := by
  filter_upwards [ae_all_iff.mpr h] with x hx
  unfold faceLength
  apply congrArg Real.sqrt
  exact Finset.sum_congr rfl fun k _ => by rw [hx k]

/-- The actual translated difference has its expected AE representative. -/
theorem translateDifference_ae (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lattice)
    (v : Lp ℂ p (law D)) :
    ((translateLp D p a v - v : Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      fun x => v (augTranslate a x) - v x := by
  filter_upwards [Lp.coeFn_sub (translateLp D p a v) v,
    coeFn_translateLp D p a v] with x hs ht
  simpa only [Pi.sub_apply, ht] using hs

/-- Taking a translated difference preserves AE agreement across exponents. -/
theorem translateDifference_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : Lattice)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) :
    ((translateLp D p a v - v : Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      ((translateLp D q a w - w : Lp ℂ q (law D)) : Ω → ℂ) := by
  have ht : (fun x => v (augTranslate a x)) =ᵐ[law D]
      (fun x => w (augTranslate a x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D a).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [translateDifference_ae D p a v,
    translateDifference_ae D q a w, h, ht] with x hv hw hx htx
  rw [hv, hw, hx, htx]

/-- All four translated gradient differences agree across exponents. -/
theorem faceDifferenceLength_ae_eq_of_rows (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : Lattice)
    (v : PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)))
    (w : PiLp q (fun _ : Fin 4 => Lp ℂ q (law D)))
    (h : ∀ k : Fin 4, (v k : Ω → ℂ) =ᵐ[law D] (w k : Ω → ℂ)) :
    faceLength D p (phaseFaceDifferenceLp D p a v) =ᵐ[law D]
      faceLength D q (phaseFaceDifferenceLp D q a w) := by
  apply faceLength_ae_eq_of_rows
  intro k
  simp only [phaseFaceDifferenceLp_apply]
  exact translateDifference_ae_eq_of_input_ae_eq D p q a (v k) (w k) (h k)

/-- The actual scalar difference seminorm is independent of the choice of
the input representative. -/
theorem nearestNeighbourInputSeminorm_toLp (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Ω → ℂ) (hp : MemLp f p (law D)) :
    nearestNeighbourInputSeminorm D p (hp.toLp f) =
      ∑ a ∈ cardinalDirectionFinset,
        (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
          p (law D)).toReal := by
  unfold nearestNeighbourInputSeminorm
  apply Finset.sum_congr rfl
  intro a _
  rw [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_ae
  have ht : (fun x => hp.toLp f (augTranslate (directionVector a) x)) =ᵐ[law D]
      (fun x => f (augTranslate (directionVector a) x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D (directionVector a)).quasiMeasurePreserving.ae_eq_comp
        hp.coeFn_toLp
  filter_upwards [translateDifference_ae D p (directionVector a) (hp.toLp f),
    hp.coeFn_toLp, ht] with x hx hf htx
  rw [hx, hf, htx]

/-- The exponent conversion also transfers membership, not just a real-valued
inequality that would be vacuous if the extended norm were infinite. -/
theorem memLp_of_ae_eq {E : Type*} [NormedAddCommGroup E]
    (D : StationaryModel) (p : ℝ≥0∞) {f g : Ω → E}
    (h : f =ᵐ[law D] g) (hg : MemLp g p (law D)) : MemLp f p (law D) := by
  exact (memLp_congr_ae h).2 hg

/-- Actual scalar L2-defined correctors belong to Lp on the intersection. -/
theorem memLp_streamCorrectorOne_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (streamCorrectorOne D 2 μ (hf2.toLp f)) p (law D) :=
  memLp_of_ae_eq D p (streamCorrectorOne_L2_Lp_ae_eq D p hμ f hf2 hfp)
    (Lp.memLp _)

theorem memLp_streamCorrectorTwo_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (streamCorrectorTwo D 2 μ (hf2.toLp f)) p (law D) :=
  memLp_of_ae_eq D p (streamCorrectorTwo_L2_Lp_ae_eq D p hμ f hf2 hfp)
    (Lp.memLp _)

theorem memLp_faceLengthOne_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2
      (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f)))) p (law D) := by
  apply memLp_of_ae_eq D p (faceLength_ae_eq_of_rows D 2 p _ _
    (streamFaceOne_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))
  exact memLp_faceLength D p _

theorem memLp_faceLengthTwo_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2
      (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f)))) p (law D) := by
  apply memLp_of_ae_eq D p (faceLength_ae_eq_of_rows D 2 p _ _
    (streamFaceTwo_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))
  exact memLp_faceLength D p _

/-- Each translated Euclidean gradient length of the L2-defined first
corrector belongs to the requested Lp space. -/
theorem memLp_faceDifferenceOne_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (a : Lattice)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2 (phaseFaceDifferenceLp D 2 a
      (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f))))) p (law D) := by
  apply memLp_of_ae_eq D p (faceDifferenceLength_ae_eq_of_rows D 2 p a _ _
    (streamFaceOne_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))
  exact memLp_faceLength D p _

/-- The same integrability result for the second corrector. -/
theorem memLp_faceDifferenceTwo_onL2 (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (a : Lattice)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    MemLp (faceLength D 2 (phaseFaceDifferenceLp D 2 a
      (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f))))) p (law D) := by
  apply memLp_of_ae_eq D p (faceDifferenceLength_ae_eq_of_rows D 2 p a _ _
    (streamFaceTwo_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))
  exact memLp_faceLength D p _

/-- The input differences in the right side of eq:mul3 also have finite norms. -/
theorem memLp_inputDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lattice)
    (f : Ω → ℂ) (hfp : MemLp f p (law D)) :
    MemLp (fun x => f (augTranslate a x) - f x) p (law D) := by
  have ht : (fun x => hfp.toLp f (augTranslate a x)) =ᵐ[law D]
      (fun x => f (augTranslate a x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D a).quasiMeasurePreserving.ae_eq_comp
        hfp.coeFn_toLp
  have he : ((translateLp D p a (hfp.toLp f) - hfp.toLp f :
      Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      (fun x => f (augTranslate a x) - f x) := by
    filter_upwards [translateDifference_ae D p a (hfp.toLp f),
      hfp.coeFn_toLp, ht] with x hx hf htx
    rw [hx, hf, htx]
  exact (memLp_congr_ae he).1 (Lp.memLp _)

/-- The first `eq:mul1`, measured at exponent p on the L2-defined corrector. -/
theorem eqMul1One_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (eLpNorm (faceLength D 2
      (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f))))
      p (law D)).toReal ≤
        (4 * streamGradientMassUniformConstant p) * (eLpNorm f p (law D)).toReal := by
  have he := faceLength_ae_eq_of_rows D 2 p
    (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f)))
    (phaseFaceMapLp D p (streamCorrectorOne D p μ (hfp.toLp f)))
    (streamFaceOne_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm))
  rw [eLpNorm_congr_ae he]
  simpa only [physicalFaceLpNorm, Lp.norm_toLp] using
    eqMul1OnePhysical D p hp hμ (hfp.toLp f)

/-- The second `eq:mul1`, on the L2-defined corrector. -/
theorem eqMul1Two_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (eLpNorm (faceLength D 2
      (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f))))
      p (law D)).toReal ≤
        (4 * streamGradientMassUniformConstant p) * (eLpNorm f p (law D)).toReal := by
  have he := faceLength_ae_eq_of_rows D 2 p
    (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f)))
    (phaseFaceMapLp D p (streamCorrectorTwo D p μ (hfp.toLp f)))
    (streamFaceTwo_ae_eq_of_input_ae_eq D 2 p hμ _ _
      (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm))
  rw [eLpNorm_congr_ae he]
  simpa only [physicalFaceLpNorm, Lp.norm_toLp] using
    eqMul1TwoPhysical D p hp hμ (hfp.toLp f)

/-- The first scalar estimate is measured on the same L2 corrector. -/
theorem eqMul2One_onL2 (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (eLpNorm (streamCorrectorOne D 2 μ (hf2.toLp f)) p (law D)).toReal ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * (eLpNorm f p (law D)).toReal := by
  rw [eLpNorm_congr_ae (streamCorrectorOne_L2_Lp_ae_eq D p hμ f hf2 hfp)]
  have h := norm_streamCorrectorOne_le D p hμ (hfp.toLp f)
  rw [Lp.norm_toLp] at h
  rw [Lp.norm_def] at h
  exact h

/-- The second scalar estimate is measured on the same L2 corrector. -/
theorem eqMul2Two_onL2 (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (eLpNorm (streamCorrectorTwo D 2 μ (hf2.toLp f)) p (law D)).toReal ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * (eLpNorm f p (law D)).toReal := by
  rw [eLpNorm_congr_ae (streamCorrectorTwo_L2_Lp_ae_eq D p hμ f hf2 hfp)]
  have h := norm_streamCorrectorTwo_le D p hμ (hfp.toLp f)
  rw [Lp.norm_toLp] at h
  rw [Lp.norm_def] at h
  exact h

/-- The first summed difference estimate, on the same L2 corrector. -/
theorem eqMul3One_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ (hf2.toLp f)))))
      p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  rw [← nearestNeighbourInputSeminorm_toLp D p f hfp]
  calc
    _ = ∑ a ∈ cardinalDirectionFinset, physicalFaceLpNorm D p
        (phaseFaceDifferenceLp D p (directionVector a)
          (phaseFaceMapLp D p (streamCorrectorOne D p μ (hfp.toLp f)))) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold physicalFaceLpNorm
      rw [eLpNorm_congr_ae (faceDifferenceLength_ae_eq_of_rows D 2 p
        (directionVector a) _ _ (streamFaceOne_ae_eq_of_input_ae_eq D 2 p hμ _ _
          (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))]
    _ ≤ _ := eqMul3OnePhysical D p hp hμ (hfp.toLp f)

/-- The second summed difference estimate, on the same L2 corrector. -/
theorem eqMul3Two_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D)) :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D 2
      (phaseFaceDifferenceLp D 2 (directionVector a)
        (phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ (hf2.toLp f)))))
      p (law D)).toReal) ≤
      (4 * streamGradientMassUniformConstant p) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => f (augTranslate (directionVector a) x) - f x)
            p (law D)).toReal) := by
  rw [← nearestNeighbourInputSeminorm_toLp D p f hfp]
  calc
    _ = ∑ a ∈ cardinalDirectionFinset, physicalFaceLpNorm D p
        (phaseFaceDifferenceLp D p (directionVector a)
          (phaseFaceMapLp D p (streamCorrectorTwo D p μ (hfp.toLp f)))) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold physicalFaceLpNorm
      rw [eLpNorm_congr_ae (faceDifferenceLength_ae_eq_of_rows D 2 p
        (directionVector a) _ _ (streamFaceTwo_ae_eq_of_input_ae_eq D 2 p hμ _ _
          (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm)))]
    _ ≤ _ := eqMul3TwoPhysical D p hp hμ (hfp.toLp f)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier
