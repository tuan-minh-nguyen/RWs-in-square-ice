import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

set_option autoImplicit false
set_option warningAsError true

/-!
# Acceptance client for the fixed-ratio probability package

This file checks the exact range `16 ≤ A` used in `main.tex`, the actual-law
uniform lower bound, and the nested-circuit geometric support. It does not
assert that the external DKKLM input exists.
-/

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioProbability.Client

open SquareIce Components InfiniteVolume
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

noncomputable section

variable {D : StationaryModel}

/-- Uniform ordered opposite-circuit mass at every manuscript scale. -/
theorem mass_sq_le_fixedRatio_of_sixteen_le
    (P : ActualUniformDKKLMCircuitInput D) (seed : Lattice) {A : ℕ} (hA : 16 ≤ A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioOppositeCircuitEvent seed A) :=
  P.mass_sq_le_fixedRatio seed A (by omega)

/-- The uniform estimate is genuinely positive, with no scale-dependent
normalization or conditioning denominator. -/
theorem fixedRatio_pos_of_sixteen_le
    (P : ActualUniformDKKLMCircuitInput D) (seed : Lattice) {A : ℕ} (hA : 16 ≤ A) :
    0 < D.π (actualFixedRatioOppositeCircuitEvent seed A) :=
  P.fixedRatio_pos seed A (by omega)

/-- The exact geometric support needed by the component-localization module. -/
theorem mem_fixedRatio_gives_jordanNested
    {ω : Environment} {seed : Lattice} {A : ℕ} (hA : 16 ≤ A)
    (hω : ω ∈ actualFixedRatioOppositeCircuitEvent seed A) :
    Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed A (32 * A) (-1) 1) :=
  exists_jordanNestedSignedCircuits_of_fixedRatio (by omega) hω

/-- The probability bound remains available after reversal-safe reanchoring. -/
theorem mass_sq_le_twoOrientation_of_sixteen_le
    (P : ActualUniformDKKLMCircuitInput D) (seed : Lattice) {A : ℕ} (hA : 16 ≤ A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) :=
  P.mass_sq_le_twoOrientation seed A (by omega)

/-- Independent DKKLM application on an explicitly represented source law,
with the normalized reanchored conclusion at manuscript scales. -/
theorem mass_sq_le_normalizedTwoOrientation_of_sixteen_le
    (H : EvenHeightRepresentation) (P : RepresentedUniformDKKLMCircuitInput H D)
    (seed : Lattice) {A : ℕ} (hA : 16 ≤ A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) :=
  P.mass_sq_le_normalizedTwoOrientation seed A (by omega)

/-- Ordered source-representative form of the same independent application. -/
theorem mass_sq_le_representedFixedRatio_of_sixteen_le
    (H : EvenHeightRepresentation) (P : RepresentedUniformDKKLMCircuitInput H D)
    (seed : Lattice) {A : ℕ} (hA : 16 ≤ A) :
    P.mass * P.mass ≤ D.π (representedFixedRatioOppositeCircuitEvent H seed A) :=
  P.mass_sq_le_representedFixedRatio seed A (by omega)

#check @RepresentedUniformDKKLMCircuitInput.mass_sq_le_normalizedTwoOrientation
#check @RepresentedUniformDKKLMCircuitInput.mass_sq_le_representedFixedRatio
#check @ActualUniformDKKLMCircuitInput.mass_sq_le_fixedRatio
#check @ActualUniformDKKLMCircuitInput.fixedRatio_pos
#check @exists_jordanNestedSignedCircuits_of_fixedRatio
#check @fixedRatioTwoOrientationAtHeight_normalizedHeight_iff

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioProbability.Client
