import SquareIce.Components.Radius.RealPlanarRadiusCutoff
import SquareIce.InfiniteVolume.PhaseMassiveStreamResponse

/-!
# The massive response of a planar radius cutoff

The stream observable is the actual component sum of Section 3. We evaluate
it at the origin on the stationary checkerboard-phase law of Section 4.
-/

open Filter MeasureTheory Set RCLike
open scoped ENNReal InnerProduct InnerProductSpace ComplexConjugate

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.SaturatedActualPhase

noncomputable section

variable (D : StationaryModel)

private def radiusObservable (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) (a : Ω) : ℂ :=
  ((phaseField I M hI).toFun a.2 a.1 0 : ℂ)

private lemma radiusObservable_memLp (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) (p : ℝ≥0∞) :
    MemLp (radiusObservable I M hI) p (law D) := by
  have hm : Measurable (radiusObservable I M hI) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact Complex.measurable_ofReal.comp ((phaseField I M hI).measurable_toFun σ 0)
  apply MemLp.of_bound hm.aestronglyMeasurable (phaseField I M hI).bound
  exact ae_of_all _ fun a => by
    simpa only [radiusObservable, Complex.norm_real] using
      (phaseField I M hI).norm_le a.2 a.1 0

/-- The component sum at the origin in the indicated `Lᵖ` space. -/
def planarRadiusStream (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) (p : ℝ≥0∞) :
    Lp ℂ p (law D) := (radiusObservable_memLp D I M hI p).toLp (radiusObservable I M hI)

theorem coeFn_planarRadiusStream (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) (p : ℝ≥0∞) :
    planarRadiusStream D I M hI p =ᵐ[law D] fun a =>
      ((phaseField I M hI).toFun a.2 a.1 0 : ℂ) :=
  MemLp.coeFn_toLp _

theorem planarRadiusStream_skewAdjoint (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) :
    (phaseStreamOperator D (planarRadiusStream D I M hI ∞))† =
      -phaseStreamOperator D (planarRadiusStream D I M hI ∞) := by
  apply phaseStreamOperator_skewAdjoint
  filter_upwards [coeFn_planarRadiusStream D I M hI ∞] with a ha
  rw [ha, Complex.conj_ofReal]

/-- Proposition 4.2 for the actual field selected by a bounded set of planar radii. -/
theorem planarRadiusMassiveResponse (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {m : ℝ} (hm : 0 < m) (ξ : Axis → ℝ) :
    let B := phaseStreamOperator D (planarRadiusStream D I M hI ∞)
    let F := phaseStreamForcing D (planarRadiusStream D I M hI 2) ξ
    let Δ := phaseMassiveStreamResponse D B (planarRadiusStream_skewAdjoint D I M hI) hm F
    0 ≤ Δ ∧ Δ ≤ ‖phaseMassiveInverseSqrt D hm F‖ ^ 2 ∧
    IsGreatest (Set.range fun f : phaseH D =>
      2 * re ⟪F, f⟫_ℂ - re ⟪f, phaseFaceMassiveOperator D m f⟫_ℂ -
        re ⟪B f, phaseMassiveInverse D hm (B f)⟫_ℂ) Δ :=
  phaseMassiveStreamResponse_bounds_variational D _
    (planarRadiusStream_skewAdjoint D I M hI) hm _

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
