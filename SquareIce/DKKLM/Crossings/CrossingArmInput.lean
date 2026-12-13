import SquareIce.Components.Annuli.ActualContinuousCircuitDefect
import SquareIce.Components.Crossings.OrderedRectangleCrossings

/-! The full-plane DKKLM estimates used in the component arguments in
Section 3, arXiv:2603.06268v1, Lemma 19.1 and Theorem 19.7. -/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory

namespace SquareIce.UnpinnedDKKLM

open InfiniteVolume
open SquareIce.OrderedRectangleCrossings

noncomputable section

/-- The source law and its cited `c = 1` probability inputs used by the native
transfer.  The two rectangle hypotheses are the full-plane specialization of
DKKLM Lemma 19.1 with the whole-space exterior event.  The two arm hypotheses
are the analogous specialization of Theorem 19.7.  The source-to-arrow law and
unpinned-height assertions are hypotheses as well; none is manufactured here. -/
structure SourceInput {Ω : Type*} [MeasurableSpace Ω]
    (D : StationaryModel) (μ : Measure Ω) (arrows : Ω → Environment)
    (height : Ω → Lattice → ℤ) where
  arrows_aemeasurable : AEMeasurable arrows μ
  map_arrows : Measure.map arrows μ = D.π
  heightRep_even : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0)
  beta : ℝ
  beta_pos : 0 < beta
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  rectangle_plus : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ),
    32 ≤ t → μ {s | HasOrderedCrossings (height s) x (crossingN t) d 1 (2*m)} ≤
      ENNReal.ofReal (q^m)
  rectangle_minus : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ),
    32 ≤ t → μ {s | HasOrderedCrossings (height s) x (crossingN t) d (-1) (2*m)} ≤
      ENNReal.ofReal (q^m)
  arm_plus : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ),
    4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ≤
        ENNReal.ofReal (Real.rpow (r / R) (beta * (m : ℝ)^2))
  arm_minus : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ),
    4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
      μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} ≤
        ENNReal.ofReal (Real.rpow (r / R) (beta * (m : ℝ)^2))

end
end SquareIce.UnpinnedDKKLM
