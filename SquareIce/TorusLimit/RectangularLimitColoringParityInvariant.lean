import SquareIce.TorusLimit.ShiftedColoringParityInvariant
import SquareIce.TorusLimit.MaxEntropyInvariantConditioning
import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Colour rotation of even-translation events in the square-ice limit

For the colouring obtained from the raw rectangular torus limit, we obtain the
full translation zero-one law using maximality of the entropy and the cited
uniqueness of the stationary maximal-entropy colouring.
-/

open MeasureTheory Set

namespace SquareIce.TorusLimit.M7

open SquareIce.InfiniteVolume SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open InvariantConditioning

/-- For the independently shifted proper colouring of the square-ice limit,
global colour addition fixes every measurable event invariant under even-face
translations, almost surely. -/
theorem ae_mem_iff_colorTranslation_one_of_rectangularLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {A : Set ProperColoring} (hA : MeasurableSet A)
    (hinv : ∀ z : Lattice, EvenFace z → nativeColorTranslate z ⁻¹' A = A) :
    ∀ᵐ c ∂(shiftedColoringLaw H.law : Measure ProperColoring),
      c ∈ A ↔ colorTranslation 1 c ∈ A := by
  have hmax := isMaxEntropyColoringLaw_shifted_rectangularLimit H
  have hext := isExtremalStationaryColoringLaw_of_uniqueness_boxTopologicalEntropy U hmax
  apply ae_mem_iff_colorTranslation_one_of_evenFace_invariant H.law ?_ hA hinv
  intro B hB hBinv
  rcases measureReal_eq_zero_or_one_of_isExtremalStationaryColoringLaw hmax hext hB hBinv
    with h0 | h1
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)
  · refine Or.inr ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp ?_)
    simpa only [Measure.real_def, ENNReal.toReal_one] using h1

end SquareIce.TorusLimit.M7
