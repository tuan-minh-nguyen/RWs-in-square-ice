import SquareIce.Components.Signs.CoherentE3Consumer
import SquareIce.Components.Radius.ComponentNormalizedProtectiveTail

/-! Cross-dyadic orthogonality for literal two-endpoint increments. -/
open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

/-- Expand a two-endpoint increment into four cross-band products and use the
coherent sign law on each product. No legacy unrestricted E3 premise occurs. -/
theorem integral_normalizedIncrementBetween_dyadic_mul_of_ne
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, normalizedIncrementBetween
        (AEActualBandData.dyadicBand D hfinite m) x y ω *
        normalizedIncrementBetween
        (AEActualBandData.dyadicBand D hfinite n) x y ω ∂D.π) = 0 := by
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  have hxx : (∫ ω, AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn x ω ∂D.π) = 0 :=
    integral_originalCrossMoment_of_ne_of_unsignedKernel S hfinite hmn x x
  have hxy : (∫ ω, AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω ∂D.π) = 0 :=
    integral_originalCrossMoment_of_ne_of_unsignedKernel S hfinite hmn x y
  have hyx : (∫ ω, AEActualBandData.normalizedValue Bm y ω *
      AEActualBandData.normalizedValue Bn x ω ∂D.π) = 0 :=
    integral_originalCrossMoment_of_ne_of_unsignedKernel S hfinite hmn y x
  have hyy : (∫ ω, AEActualBandData.normalizedValue Bm y ω *
      AEActualBandData.normalizedValue Bn y ω ∂D.π) = 0 :=
    integral_originalCrossMoment_of_ne_of_unsignedKernel S hfinite hmn y y
  let V (B : AEActualBandData D OddFaceIndex) (z : Lattice) (ω : Environment) :=
    AEActualBandData.normalizedValue B z ω
  have Ixx : Integrable (fun ω => V Bm x ω * V Bn x ω) D.π :=
    (memLp_normalizedValue Bm x 2).integrable_mul (memLp_normalizedValue Bn x 2)
  have Ixy : Integrable (fun ω => V Bm x ω * V Bn y ω) D.π :=
    (memLp_normalizedValue Bm x 2).integrable_mul (memLp_normalizedValue Bn y 2)
  have Iyx : Integrable (fun ω => V Bm y ω * V Bn x ω) D.π :=
    (memLp_normalizedValue Bm y 2).integrable_mul (memLp_normalizedValue Bn x 2)
  have Iyy : Integrable (fun ω => V Bm y ω * V Bn y ω) D.π :=
    (memLp_normalizedValue Bm y 2).integrable_mul (memLp_normalizedValue Bn y 2)
  calc
    (∫ ω, normalizedIncrementBetween Bm x y ω *
        normalizedIncrementBetween Bn x y ω ∂D.π) =
        ∫ ω, ((V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω) -
          V Bm y ω * V Bn x ω) + V Bm y ω * V Bn y ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold normalizedIncrementBetween V
      ring
    _ = ((∫ ω, V Bm x ω * V Bn x ω ∂D.π) -
          (∫ ω, V Bm x ω * V Bn y ω ∂D.π) -
          (∫ ω, V Bm y ω * V Bn x ω ∂D.π)) +
          ∫ ω, V Bm y ω * V Bn y ω ∂D.π := by
      have hadd := integral_add (μ := D.π)
        (f := fun ω => (V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω) -
          V Bm y ω * V Bn x ω)
        (g := fun ω => V Bm y ω * V Bn y ω) ((Ixx.sub Ixy).sub Iyx) Iyy
      have hsub₁ := integral_sub (μ := D.π)
        (f := fun ω => V Bm x ω * V Bn x ω - V Bm x ω * V Bn y ω)
        (g := fun ω => V Bm y ω * V Bn x ω) (Ixx.sub Ixy) Iyx
      have hsub₂ := integral_sub (μ := D.π)
        (f := fun ω => V Bm x ω * V Bn x ω)
        (g := fun ω => V Bm x ω * V Bn y ω) Ixx Ixy
      rw [hadd, hsub₁, hsub₂]
    _ = 0 := by rw [hxx, hxy, hyx, hyy]; ring

end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
