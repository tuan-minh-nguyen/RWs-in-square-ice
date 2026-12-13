import SquareIce.Components.Annuli.DKKLMLogLinearWholeSpace

set_option warningAsError true

/-!
# Direct two-orientation whole-space DKKLM source assembly

This module only packages an explicitly supplied source law, its exact arrow
marginal and AE height representation, and both orientations of the literal
whole-space DKKLM rectangle and quadratic-arm estimates.  It proves none of
those source statistics.  No spin-flip, arrow-reversal, component-flip,
rounded-radius, or exterior-conditional substitute is used.
-/

open scoped ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- Construct the existing common source package directly from both oriented
whole-space estimates.  The rectangle source uses aspect ratio `48` and the
natural threshold `2*m`; the two arm sources retain their real centre, real
radii, clipped continuous paths and exact quadratic exponent.  The remaining
substantive premises are precisely `hrect` and `harm`, together with the exact
source arrow/height data. -/
noncomputable def SourceInput.ofWholeSpaceOrientedDKKLM
    {Ω : Type*} [MeasurableSpace Ω] (D : StationaryModel) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (arrows : Ω → Environment)
    (height : Ω → Lattice → ℤ)
    (harrows : AEMeasurable arrows μ) (hmap : Measure.map arrows μ = D.π)
    (hrep : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (cLin : ℝ) (hcLin : 0 < cLin) (hcLin1 : cLin < 1)
    (cArm : ℝ) (hcArm : 0 < cArm)
    (hrect : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ) (sign : ℤ),
      sign = 1 ∨ sign = -1 → 32 ≤ t →
        (μ[|Set.univ])
          {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
          ENNReal.ofReal ((1 - cLin ^ (48 : ℝ)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ) (s t : ℤ),
      ((s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1)) →
      4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
        (μ[|Set.univ])
          {u | m ≤ continuousSignedK (height u) x r R hshift s t} ≤
          ENNReal.ofReal ((r / R) ^ (cArm * (m : ℝ)^2))) :
    SourceInput D μ arrows height := by
  let Hrect := rectangle_plus_minus_of_wholeSpace_loglin
    height hcLin hcLin1 hrect
  refine
    { arrows_aemeasurable := harrows
      map_arrows := hmap
      heightRep_even := hrep
      beta := cArm
      beta_pos := hcArm
      q := logLinearQ cLin
      q_pos := Hrect.1
      q_lt_one := Hrect.2.1
      rectangle_plus := Hrect.2.2.1
      rectangle_minus := Hrect.2.2.2
      arm_plus := ?_
      arm_minus := ?_ }
  · intro x R r m hr hrR hshift
    exact measure_continuousSignedK_le_quadratic_of_wholeSpace
      height x R r m cArm 1 (-1)
      (harm x R r m 1 (-1) (Or.inl ⟨rfl, rfl⟩)) hr hrR hshift
  · intro x R r m hr hrR hshift
    exact measure_continuousSignedK_le_quadratic_of_wholeSpace
      height x R r m cArm (-1) 1
      (harm x R r m (-1) 1 (Or.inr ⟨rfl, rfl⟩)) hr hrR hshift

end

end SquareIce.UnpinnedDKKLM
