import SquareIce.Components.AEPhaseSwitchedActualBand
import SquareIce.Components.SaturatedActualDyadicBand

/-!
# All odd-component finiteness from one stationary radius tail

Even translations act transitively on odd faces: the difference of two odd
faces is an even face.  Consequently, on a stationary model, the literal
polynomial tail of `componentRadiusTop` at one odd seed implies the same tail,
with the same constants, at every odd seed.  We then obtain both the per-seed
finiteness field consumed by `AEActualBandData.dyadicBand` and one common
full-measure event on which every odd-face component is finite.

The single-seed tail is retained as an ordinary hypothesis.  This module does
not prove the DKKLM arm/radius theorem, identify a Gibbs law, or prove any
moment, cell-statistics, sign, response, or QIP statement.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume ComponentTranslation

/-- The difference of two odd faces is even.  Thus every odd face is an even
translate of any fixed odd reference face. -/
lemma evenFace_sub_of_oddFace {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) : EvenFace (x - y) := by
  unfold OddFace at hx hy
  unfold EvenFace
  change Even ((x.1 - y.1) + (x.2 - y.2))
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- Stationarity spreads the literal top-valued component-radius tail from one
odd seed to every odd seed, without changing `C`, `β`, or the range `64 ≤ L`.
The source tail remains an external DKKLM input; only its translation is proved
here. -/
theorem dkklmRadiusTail_oddFace_of_single (D : StationaryModel)
    (seed : Lattice) (hseed : OddFace seed) (C β : ℝ)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∀ (i : OddFaceIndex) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) i.1} ≤
        ENNReal.ofReal (C * L ^ (-β)) := by
  intro i L hL
  have hz : EvenFace (seed - i.1) := evenFace_sub_of_oddFace hseed i.2
  simpa only [sub_sub_cancel] using
    (dkklmRadiusTail_shiftedSeed D hz seed C β htail L hL)

/-- The exact per-odd-seed almost-sure finiteness field used by the saturated
actual dyadic bands, obtained from the radius tail at just one odd seed. -/
theorem ae_finiteComponent_oddFaces_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω := by
  intro i
  exact ae_finiteComponent_of_dkklm_radius_tail D i.1 C β hβ
    (dkklmRadiusTail_oddFace_of_single D seed hseed C β htail i)

/-- One common full-measure event on which every literal odd-face complementary
component is finite.  This is the simultaneous form of the preceding dyadic
band input, not an all-environment finiteness assertion. -/
theorem ae_allOddFacesFinite_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω := by
  exact ae_all_iff.mpr
    (ae_finiteComponent_oddFaces_of_single_dkklmRadiusTail
      D seed hseed C β hβ htail)

/-- The saturated actual band constructed from the one-seed tail has the
existing `AllFiniteAt` property almost everywhere.  Its scale is arbitrary and
plays no role in component finiteness. -/
theorem ae_allFiniteAt_saturated_of_single_dkklmRadiusTail
    (D : StationaryModel) (scale : ℝ) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    let hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω :=
      ae_finiteComponent_oddFaces_of_single_dkklmRadiusTail
        D seed hseed C β hβ htail
    ∀ᵐ ω ∂D.π, (AEActualBandData.saturated D scale hfinite).AllFiniteAt ω := by
  dsimp only
  exact AEActualBandData.ae_allFiniteAt _

end ComponentBandBridge
end SquareIce
