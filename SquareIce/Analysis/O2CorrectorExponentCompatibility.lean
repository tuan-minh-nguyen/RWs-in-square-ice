import SquareIce.Analysis.O2PhysicalFaceLp

/-!
# O2: one massive corrector on the intersection of two Lp spaces

The paper defines the corrector in L2 and estimates that same function in Lp.
The summable coefficient series at positive mass gives a common
almost-everywhere representative across all admissible exponents, including
each of the four gradient components. No convergence at mass zero is used.

Independent O2 development module, pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveHeat

noncomputable section

/-- The same absolutely summable coefficient sequence acts identically on
almost-everywhere equal inputs in two possibly different Lp spaces. -/
theorem convolution_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {K : Lattice → ℂ} (hK : Summable K)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) :
    (convolutionOperator D p K v : Ω → ℂ) =ᵐ[law D]
      (convolutionOperator D q K w : Ω → ℂ) := by
  have ht (z : Lattice) : (fun x => v (augTranslate z x)) =ᵐ[law D]
      (fun x => w (augTranslate z x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D z).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [coeFn_convolutionOperator D p hK v,
    coeFn_convolutionOperator D q hK w, ae_all_iff.mpr ht] with x hv hw hx
  calc
    (convolutionOperator D p K v : Ω → ℂ) x =
        ∑' z : Lattice, K z * v (augTranslate z x) := hv
    _ = ∑' z : Lattice, K z * w (augTranslate z x) :=
      tsum_congr fun z => by rw [hx z]
    _ = (convolutionOperator D q K w : Ω → ℂ) x := hw.symm

/-- Agreement of the two realizations of the first scalar corrector. -/
theorem streamCorrectorOne_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) :
    (streamCorrectorOne D p μ v : Ω → ℂ) =ᵐ[law D]
      (streamCorrectorOne D q μ w : Ω → ℂ) := by
  rw [streamCorrectorOne_eq_reflectA1_convolution D p hμ,
    streamCorrectorOne_eq_reflectA1_convolution D q hμ]
  exact convolution_ae_eq_of_input_ae_eq D p q (summable_reflectA1 hμ) v w h

/-- Agreement of the two realizations of the second scalar corrector. -/
theorem streamCorrectorTwo_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) :
    (streamCorrectorTwo D p μ v : Ω → ℂ) =ᵐ[law D]
      (streamCorrectorTwo D q μ w : Ω → ℂ) := by
  rw [streamCorrectorTwo_eq_reflectA2_convolution D p hμ,
    streamCorrectorTwo_eq_reflectA2_convolution D q hμ]
  exact convolution_ae_eq_of_input_ae_eq D p q (summable_reflectA2 hμ) v w h

/-- Agreement of every row of the first face-gradient corrector. -/
theorem streamFaceOne_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) (k : Fin 4) :
    (phaseFaceMapLp D p (streamCorrectorOne D p μ v) k : Ω → ℂ) =ᵐ[law D]
      (phaseFaceMapLp D q (streamCorrectorOne D q μ w) k : Ω → ℂ) := by
  change (phaseComponentLp D p k (streamCorrectorOne D p μ v) : Ω → ℂ) =ᵐ[law D]
    (phaseComponentLp D q k (streamCorrectorOne D q μ w) : Ω → ℂ)
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D p hμ,
    ← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D q hμ]
  exact convolution_ae_eq_of_input_ae_eq D p q (summable_streamGradientKernelOne hμ k) v w h

/-- Agreement of every row of the second face-gradient corrector. -/
theorem streamFaceTwo_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) (k : Fin 4) :
    (phaseFaceMapLp D p (streamCorrectorTwo D p μ v) k : Ω → ℂ) =ᵐ[law D]
      (phaseFaceMapLp D q (streamCorrectorTwo D q μ w) k : Ω → ℂ) := by
  change (phaseComponentLp D p k (streamCorrectorTwo D p μ v) : Ω → ℂ) =ᵐ[law D]
    (phaseComponentLp D q k (streamCorrectorTwo D q μ w) : Ω → ℂ)
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D p hμ,
    ← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D q hμ]
  exact convolution_ae_eq_of_input_ae_eq D p q (summable_streamGradientKernelTwo hμ k) v w h

/-- In particular the scalar corrector estimated in Lp agrees with the
corrector defined in L2 on the manuscript's intersection of spaces. -/
theorem streamCorrectorOne_L2_Lp_ae_eq (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (h2 : MemLp f 2 (law D)) (hp : MemLp f p (law D)) :
    (streamCorrectorOne D 2 μ (h2.toLp f) : Ω → ℂ) =ᵐ[law D]
      (streamCorrectorOne D p μ (hp.toLp f) : Ω → ℂ) :=
  streamCorrectorOne_ae_eq_of_input_ae_eq D 2 p hμ _ _
    (h2.coeFn_toLp.trans hp.coeFn_toLp.symm)

/-- The same L2/Lp compatibility for the second corrector. -/
theorem streamCorrectorTwo_L2_Lp_ae_eq (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (h2 : MemLp f 2 (law D)) (hp : MemLp f p (law D)) :
    (streamCorrectorTwo D 2 μ (h2.toLp f) : Ω → ℂ) =ᵐ[law D]
      (streamCorrectorTwo D p μ (hp.toLp f) : Ω → ℂ) :=
  streamCorrectorTwo_ae_eq_of_input_ae_eq D 2 p hμ _ _
    (h2.coeFn_toLp.trans hp.coeFn_toLp.symm)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility
