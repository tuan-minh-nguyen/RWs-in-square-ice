import SquareIce.Analysis.Multipliers.B2A2MassUniformLp
import SquareIce.Analysis.Multipliers.B1A1RawWeakOneOne

/-!
# Mass-uniform finite-`p` strong bounds for full raw B1A1

The full raw B1A1 convolution is the negative coordinate swap of full raw
B2A2 convolution. Counting measure and every `eLpNorm` are invariant under
this swap. Consequently the verified finite-`p` strong estimate for B2A2
transports to B1A1 with exactly the same mass-independent constant. This is
still a raw scalar estimate, not a phase/action estimate.
-/

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transference.Untruncated DiscreteMikhlin

/-- Transport an arbitrary strong `(p,p)` estimate from full raw B2A2 to full
raw B1A1, with no change of constant. -/
theorem hasStrongType_massiveB1A1Kernel_of_periodicB2A2 {μ : ℝ}
    (hμ : 0 < μ) {p C : ℝ≥0∞}
    (hstrong : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count C := by
  intro f hf
  have hfSwap : MemLp (f ∘ twoIndexSwap) p Measure.count :=
    memLp_comp_twoIndexSwap hf
  have h := hstrong (f ∘ twoIndexSwap) hfSwap
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hconv : kernelConvolution (massiveB1A1Kernel μ) f =
      -(kernelConvolution (periodicB2A2Kernel μ)
        (f ∘ twoIndexSwap) ∘ twoIndexSwap) := by
    funext n
    exact kernelConvolution_massiveB1A1_eq_neg_swap_periodicB2A2 hμ f n
  rw [hconv, eLpNorm_neg]
  calc
    eLpNorm (kernelConvolution (periodicB2A2Kernel μ)
        (f ∘ twoIndexSwap) ∘ twoIndexSwap) p Measure.count =
        eLpNorm (kernelConvolution (periodicB2A2Kernel μ)
          (f ∘ twoIndexSwap)) p Measure.count :=
      eLpNorm_comp_measurePreserving h.1 measurePreserving_twoIndexSwap_count
    _ ≤ C * eLpNorm (f ∘ twoIndexSwap) p Measure.count := h.2
    _ = C * eLpNorm f p Measure.count := by rw [eLpNorm_comp_twoIndexSwap]

/-- **Mass-uniform strong `(p,p)` estimate for the full untruncated raw B1A1
convolution.** The constant is literally the accepted B2A2 three-branch
constant and hence is independent of `μ`. -/
theorem hasStrongType_kernelConvolution_massiveB1A1_mass_uniform_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count
      (periodicB2A2MassUniformStrongConstant p : ℝ≥0∞) :=
  hasStrongType_massiveB1A1Kernel_of_periodicB2A2 hμ
    (hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite
      hμ hp hpTop)

end
end SquareIce.MassiveMultiplier
