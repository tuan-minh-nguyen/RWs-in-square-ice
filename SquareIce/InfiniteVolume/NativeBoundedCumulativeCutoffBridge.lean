/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N2xiBridge
import SquareIce.Probability.Corrector.NormalizedDyadicChangingCell

/-!
# Bounded-covariant and native even-covariant cumulative cutoff dictionaries

`FiniteRangeFaceField` requires a finite set of whole lattice functions.  The
actual cumulative normalized cutoff need not have that property.  This file
removes only that requirement from the native `N2` bridge: the replacement is
an arbitrary `BoundedCovariantFaceField`, with the same three explicit path
identities retained as premises.

The second part constructs the literal finite dyadic sum.  It is bounded,
measurable and covariant under every even lattice translation, and its
endpoint differences are exactly the cumulative native path sums a.e.  This
yields a canonical even-covariant three-path dictionary.  Full odd covariance
is deliberately not asserted.  A promotion theorem records exactly the
full-covariant representative/four-face agreement needed to enter the bounded
`N2` bridge.  The checkerboard-phase field is displayed separately: its value
formula is not silently identified with the unphased native field.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- A bounded covariant field determines the same bounded scalar cutoff stream
as before, without finite range in the whole function space. -/
noncomputable def boundedCutoffFace {D : StationaryModel}
    (E : BoundedCovariantFaceField) : StreamBoundedFace D where
  toFun ω := E.toFun ω 0
  measurable_toFun := E.measurable_toFun 0
  bound := E.bound
  norm_le ω := E.norm_le ω 0

@[simp] lemma boundedCutoffFace_apply {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) :
    (boundedCutoffFace (D := D) E).toFun ω = E.toFun ω 0 := rfl

@[simp] lemma boundedCutoffFace_translate {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) (z : Lattice) :
    (boundedCutoffFace (D := D) E).toFun (translate z ω) = E.toFun ω z := by
  simpa using E.covariant z ω 0

@[simp] lemma boundedCutoffFace_complex {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) :
    (boundedCutoffFace (D := D) E).complex ω = (E.toFun ω 0 : ℂ) := rfl

@[simp] lemma boundedCutoffFace_complex_translate {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) (z : Lattice) :
    (boundedCutoffFace (D := D) E).complex (translate z ω) = (E.toFun ω z : ℂ) := by
  change (((boundedCutoffFace (D := D) E).toFun (translate z ω) : ℝ) : ℂ) = _
  rw [boundedCutoffFace_translate]

/-- The `W`-face coefficient for a bounded covariant cutoff, pointwise. -/
lemma omittedNegYFace_boundedCutoffFace_complex {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) :
    (omittedNegYFace D (boundedCutoffFace E)).complex ω =
      (normalizedHeight ω (-step 1) : ℂ) -
        ((E.toFun ω (-step 1) : ℂ) - E.toFun ω 0) := by
  rw [← fullHeightNegYFace_eq_height D ω]
  simp [omittedNegYFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, BoundedCovariantFaceField.covariant]

/-- The `U`-face coefficient for a bounded covariant cutoff, pointwise. -/
lemma omittedNegXFace_boundedCutoffFace_complex {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) :
    (omittedNegXFace D (boundedCutoffFace E)).complex ω =
      (normalizedHeight ω (-step 0) : ℂ) -
        ((E.toFun ω (-step 0) : ℂ) - E.toFun ω 0) := by
  rw [← fullHeightNegXFace_eq_height D ω]
  simp [omittedNegXFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, BoundedCovariantFaceField.covariant]

/-- The diagonal coefficient for a bounded covariant cutoff, pointwise. -/
lemma omittedNegDiagonalFace_boundedCutoffFace_complex {D : StationaryModel}
    (E : BoundedCovariantFaceField) (ω : Environment) :
    (omittedNegDiagonalFace D (boundedCutoffFace E)).complex ω =
      (normalizedHeight ω (-(step 0 + step 1)) : ℂ) -
        ((E.toFun ω (-(step 0 + step 1)) : ℂ) - E.toFun ω 0) := by
  rw [← fullHeightNegDiagonalFace_eq_height D ω]
  simp [omittedNegDiagonalFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment, BoundedCovariantFaceField.covariant]

/-- Covariance propagates the chosen finite-range bound at the origin to every
face.  No additional numerical bound premise is needed. -/
noncomputable def toBoundedCovariantFaceField
    (G : FiniteRangeFaceField) : BoundedCovariantFaceField where
  toFun := G.data.toFun
  measurable_toFun x := (measurable_pi_apply x).comp G.data.measurable_toFun
  bound := Classical.choose (G.data.bound_comp (fun H : Lattice → ℝ => H 0))
  norm_le ω x := by
    calc
      ‖G.data.toFun ω x‖ = ‖G.data.toFun (translate x ω) 0‖ := by
        rw [G.covariant]
        simp
      _ ≤ Classical.choose (G.data.bound_comp (fun H : Lattice → ℝ => H 0)) :=
        Classical.choose_spec (G.data.bound_comp (fun H : Lattice → ℝ => H 0))
          (translate x ω)
  covariant := G.covariant

@[simp] theorem toBoundedCovariantFaceField_apply
    (G : FiniteRangeFaceField) (ω : Environment) (x : Lattice) :
    (toBoundedCovariantFaceField G).toFun ω x = G.data.toFun ω x := rfl

/-- The generalized cutoff stream is literally the original one on finite-range
inputs, including its chosen bound. -/
theorem boundedCutoffFace_toBoundedCovariantFaceField {D : StationaryModel}
    (G : FiniteRangeFaceField) :
    boundedCutoffFace (D := D) (toBoundedCovariantFaceField G) = cutoffFace D G := rfl

end
end SquareIce.InfiniteVolume.StationaryModel


namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- The non-finite-range replacement for `CumulativeCutoffDictionary`.  The
three paths and all three native gradient equalities remain mandatory. -/
structure BoundedCumulativeCutoffDictionary
    (D : StationaryModel) (G : BoundedCovariantFaceField) (N : ℕ) where
  negYPath : ComponentFacePath 0 (-step 1)
  negXPath : ComponentFacePath 0 (-step 0)
  negDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1))
  negY_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-step 1) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negYPath
  negX_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-step 0) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negXPath
  negDiagonal_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-(step 0 + step 1)) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negDiagonalPath

/-- The old dictionary injects into the bounded-covariant replacement. -/
noncomputable def CumulativeCutoffDictionary.toBounded
    {D : StationaryModel} {G : FiniteRangeFaceField} {N : ℕ}
    (C : CumulativeCutoffDictionary D G N) :
    BoundedCumulativeCutoffDictionary D
      (StationaryModel.toBoundedCovariantFaceField G) N where
  negYPath := C.negYPath
  negXPath := C.negXPath
  negDiagonalPath := C.negDiagonalPath
  negY_gradient := C.negY_gradient
  negX_gradient := C.negX_gradient
  negDiagonal_gradient := C.negDiagonal_gradient

/-- Exact `W`-face/native-tail identity without finite range. -/
theorem omittedNegYFace_toLp_eq_nativeComplexTail_bounded
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N) :
    (omittedNegYFace D (StationaryModel.boundedCutoffFace G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1) := by
  apply Lp.ext
  filter_upwards [(omittedNegYFace D
      (StationaryModel.boundedCutoffFace G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-step 1) N C.negYPath, C.negY_gradient]
    with ω hface htail hgradient
  rw [hface, htail, StationaryModel.omittedNegYFace_boundedCutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- Exact `U`-face/native-tail identity without finite range. -/
theorem omittedNegXFace_toLp_eq_nativeComplexTail_bounded
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N) :
    (omittedNegXFace D (StationaryModel.boundedCutoffFace G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0) := by
  apply Lp.ext
  filter_upwards [(omittedNegXFace D
      (StationaryModel.boundedCutoffFace G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-step 0) N C.negXPath, C.negX_gradient]
    with ω hface htail hgradient
  rw [hface, htail, StationaryModel.omittedNegXFace_boundedCutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- Exact diagonal-face/native-tail identity without finite range. -/
theorem omittedNegDiagonalFace_toLp_eq_nativeComplexTail_bounded
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N) :
    (omittedNegDiagonalFace D (StationaryModel.boundedCutoffFace G)).toLp 2 =
      nativeComplexTail D (actualOddFiniteField D E hradius)
        N (-(step 0 + step 1)) := by
  apply Lp.ext
  filter_upwards [(omittedNegDiagonalFace D
      (StationaryModel.boundedCutoffFace G)).coeFn_toLp 2,
    coeFn_nativeComplexTail_of_crossingArmTails D E hradius hβ
      (-(step 0 + step 1)) N C.negDiagonalPath, C.negDiagonal_gradient]
    with ω hface htail hgradient
  rw [hface, htail,
    StationaryModel.omittedNegDiagonalFace_boundedCutoffFace_complex]
  have hg := congrArg (fun r : ℝ => (r : ℂ)) hgradient
  push_cast at hg ⊢
  rw [normalizedHeight_zero]
  push_cast
  rw [hg]
  ring

/-- The literal two-axis `N2xi` amplitude for a bounded covariant cutoff. -/
noncomputable def boundedCelmass2N2xi
    (D : StationaryModel) (G : BoundedCovariantFaceField)
    (P : FiniteCell.Datum2) : ℝ :=
  let xi := fun i => (WithLp.fst P).ofLp i
  |xi 0 + xi 1| *
      (‖(omittedNegYFace D (StationaryModel.boundedCutoffFace G)).toLp 2‖ +
        ‖(omittedNegXFace D (StationaryModel.boundedCutoffFace G)).toLp 2‖) +
    |xi 0 - xi 1| *
      ‖(omittedNegDiagonalFace D (StationaryModel.boundedCutoffFace G)).toLp 2‖

lemma boundedCelmass2N2xi_nonneg
    (D : StationaryModel) (G : BoundedCovariantFaceField)
    (P : FiniteCell.Datum2) : 0 ≤ boundedCelmass2N2xi D G P := by
  unfold boundedCelmass2N2xi
  dsimp only
  positivity

/-- Conservative extension of the original `celmass2N2xi` definition. -/
theorem boundedCelmass2N2xi_toBoundedCovariantFaceField
    (D : StationaryModel) (G : FiniteRangeFaceField) (P : FiniteCell.Datum2) :
    boundedCelmass2N2xi D (StationaryModel.toBoundedCovariantFaceField G) P =
      celmass2N2xi D G P := by
  unfold boundedCelmass2N2xi celmass2N2xi
  rw [StationaryModel.boundedCutoffFace_toBoundedCovariantFaceField]

/-- Exact three-face native formula for the bounded covariant amplitude. -/
theorem boundedCelmass2N2xi_eq_native_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N) (P : FiniteCell.Datum2) :
    boundedCelmass2N2xi D G P =
      let xi := fun i => (WithLp.fst P).ofLp i
      |xi 0 + xi 1| *
        (‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1)‖ +
          ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0)‖) +
      |xi 0 - xi 1| *
        ‖nativeComplexTail D (actualOddFiniteField D E hradius)
          N (-(step 0 + step 1))‖ := by
  rw [boundedCelmass2N2xi, omittedNegYFace_toLp_eq_nativeComplexTail_bounded
      D E hradius hβ N G C,
    omittedNegXFace_toLp_eq_nativeComplexTail_bounded D E hradius hβ N G C,
    omittedNegDiagonalFace_toLp_eq_nativeComplexTail_bounded D E hradius hβ N G C]

/-- The native geometric shifted-tail bound for the bounded covariant `N2xi`
amplitude, retaining the two distinct axis weights. -/
theorem boundedCelmass2N2xi_le_native_weight_mul_tailBound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N) (P : FiniteCell.Datum2) :
    boundedCelmass2N2xi D G P ≤
      (2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
        nativeShiftedTailBound E.beta N := by
  rw [boundedCelmass2N2xi_eq_native_of_crossingArmTails D E hradius hβ N G C]
  dsimp only
  let xi := fun i => (WithLp.fst P).ofLp i
  let A := nativeShiftedTailBound E.beta N
  have hy := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-step 1) N
  have hx := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-step 0) N
  have hd := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (-(step 0 + step 1)) N
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 1)‖ ≤ A at hy
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (-step 0)‖ ≤ A at hx
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius)
    N (-(step 0 + step 1))‖ ≤ A at hd
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  calc
    _ ≤ |xi 0 + xi 1| * (A + A) + |xi 0 - xi 1| * A := by gcongr
    _ = (2 * |xi 0 + xi 1| + |xi 0 - xi 1|) * A := by ring

/-- Common-scale form, with exactly the same factor `4` as the finite-range
native budget. -/
theorem four_mul_commonScale_boundedCelmass2N2xi_sq_le_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) {r s : ℝ} (hrs : 0 ≤ r * s) :
    4 * (r * s * boundedCelmass2N2xi D G P) ^ 2 ≤
      4 * (r * s *
        ((2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
          |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
          nativeShiftedTailBound E.beta N)) ^ 2 := by
  have hN := boundedCelmass2N2xi_le_native_weight_mul_tailBound
    D E hradius hβ N G C P
  have hN0 : 0 ≤ boundedCelmass2N2xi D G P := boundedCelmass2N2xi_nonneg D G P
  have ht0 : 0 ≤ (2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
      |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
      nativeShiftedTailBound E.beta N :=
    mul_nonneg (by positivity) (nativeShiftedTailBound_nonneg hβ N)
  have hsq := (sq_le_sq₀ (mul_nonneg hrs hN0) (mul_nonneg hrs ht0)).mpr
    (mul_le_mul_of_nonneg_left hN hrs)
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- The final bounded bridge to the native budget target.  This does not prove
that budget, instantiate a full-covariant native cutoff, or prove `hN2`. -/
theorem boundedCelmass2_hN2_of_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : BoundedCovariantFaceField)
    (C : BoundedCumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) {r s C2 T : ℝ} (hrs : 0 ≤ r * s)
    (hbudget : 4 * (r * s *
      ((2 * |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1|) *
        nativeShiftedTailBound E.beta N)) ^ 2 ≤ C2 * T) :
    4 * (r * s * boundedCelmass2N2xi D G P) ^ 2 ≤ C2 * T :=
  (four_mul_commonScale_boundedCelmass2N2xi_sq_le_native_budget
    D E hradius hβ N G C P hrs).trans hbudget


/-- The unphased native finite dyadic sum is bounded and measurable.  Its
covariance is deliberately recorded only for even translations. -/
noncomputable def cumulativeUnphasedFaceField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : BoundedEvenCovariantFaceField where
  toFun ω x := ∑ n ∈ Finset.range (N + 1),
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω
  measurable_toFun x := by
    apply Finset.measurable_sum
    intro n _hn
    exact AEActualBandData.measurable_normalizedValue _ _
  bound := ∑ n ∈ Finset.range (N + 1),
    (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound
  norm_le ω x := by
    calc
      ‖∑ n ∈ Finset.range (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω‖ ≤
          ∑ n ∈ Finset.range (N + 1),
            ‖AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _hn
        exact AEActualBandData.norm_normalizedValue_le_sameScaleValueBound _ _ _
  covariant z hz ω x := by
    apply Finset.sum_congr rfl
    intro n _hn
    exact normalizedValue_translate_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite) z hz x ω

@[simp] theorem cumulativeUnphasedFaceField_apply (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) (x : Lattice) :
    (cumulativeUnphasedFaceField D hfinite N).toFun ω x =
      ∑ n ∈ Finset.range (N + 1),
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := rfl

/-- Endpoint differences of the actual finite dyadic sum are exactly the
cumulative path field on the common component-finite event. -/
theorem cumulativeUnphasedFaceField_sub_eq_pathSum (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {u v : Lattice} (p : ComponentFacePath u v) :
    ∀ᵐ ω ∂D.π,
      (cumulativeUnphasedFaceField D hfinite N).toFun ω v -
        (cumulativeUnphasedFaceField D hfinite N).toFun ω u =
          cumulativeNormalizedPathSum N ω p := by
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  rw [cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween D hfinite N p hω]
  simp only [cumulativeUnphasedFaceField_apply, normalizedIncrementBetween]
  rw [← Finset.sum_sub_distrib]

/-- The same unphased path identity on an explicitly supplied good event. -/
theorem cumulativeUnphasedFaceField_sub_eq_pathSum_of_finite (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {u v : Lattice} (p : ComponentFacePath u v) (ω : Environment)
    (hω : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    (cumulativeUnphasedFaceField D hfinite N).toFun ω v -
      (cumulativeUnphasedFaceField D hfinite N).toFun ω u =
        cumulativeNormalizedPathSum N ω p := by
  rw [cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween D hfinite N p hω]
  simp only [cumulativeUnphasedFaceField_apply, normalizedIncrementBetween]
  rw [← Finset.sum_sub_distrib]

/-- A one-edge path with explicitly retained adjacency. -/
def nativeEdgePath {u v : Lattice} (h : Adjacent u v) : ComponentFacePath u v :=
  .tail (.refl u) h

/-- Canonical origin-to-`-e₁` path. -/
def nativeNegYPath : ComponentFacePath 0 (-step 1) :=
  nativeEdgePath (Or.inr (Or.inr (Or.inr (by simp [step]; rfl))))

/-- Canonical origin-to-`-e₀` path. -/
def nativeNegXPath : ComponentFacePath 0 (-step 0) :=
  nativeEdgePath (Or.inr (Or.inl (by simp [step]; rfl)))

/-- Canonical two-edge origin-to-negative-diagonal path, passing through
`-step 0`; no square-diagonal shortcut is used. -/
def nativeNegDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1)) :=
  .tail nativeNegXPath (Or.inr (Or.inr (Or.inr (by simp [step]))))

/-- The genuinely native three-path dictionary before odd-covariance
promotion. -/
structure EvenCumulativeCutoffDictionary
    (D : StationaryModel) (G : BoundedEvenCovariantFaceField) (N : ℕ) where
  negYPath : ComponentFacePath 0 (-step 1)
  negXPath : ComponentFacePath 0 (-step 0)
  negDiagonalPath : ComponentFacePath 0 (-(step 0 + step 1))
  negY_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-step 1) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negYPath
  negX_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-step 0) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negXPath
  negDiagonal_gradient : ∀ᵐ ω ∂D.π,
    G.toFun ω (-(step 0 + step 1)) - G.toFun ω 0 =
      cumulativeNormalizedPathSum N ω negDiagonalPath

/-- The canonical actual changing-cutoff dictionary.  All three path identities
are proved; only even covariance is claimed. -/
noncomputable def nativeEvenCumulativeCutoffDictionary (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    EvenCumulativeCutoffDictionary D (cumulativeUnphasedFaceField D hfinite N) N where
  negYPath := nativeNegYPath
  negXPath := nativeNegXPath
  negDiagonalPath := nativeNegDiagonalPath
  negY_gradient := cumulativeUnphasedFaceField_sub_eq_pathSum D hfinite N nativeNegYPath
  negX_gradient := cumulativeUnphasedFaceField_sub_eq_pathSum D hfinite N nativeNegXPath
  negDiagonal_gradient :=
    cumulativeUnphasedFaceField_sub_eq_pathSum D hfinite N nativeNegDiagonalPath

/-- Exact remaining promotion step.  A fully covariant bounded field agreeing
with the unphased native field at the four demanded faces gives the bounded
`N2` dictionary.  No such representative is fabricated here. -/
noncomputable def EvenCumulativeCutoffDictionary.promote
    {D : StationaryModel} {H : BoundedEvenCovariantFaceField} {N : ℕ}
    (C : EvenCumulativeCutoffDictionary D H N) (G : BoundedCovariantFaceField)
    (hY : ∀ᵐ ω ∂D.π, G.toFun ω (-step 1) = H.toFun ω (-step 1))
    (hX : ∀ᵐ ω ∂D.π, G.toFun ω (-step 0) = H.toFun ω (-step 0))
    (hD : ∀ᵐ ω ∂D.π,
      G.toFun ω (-(step 0 + step 1)) = H.toFun ω (-(step 0 + step 1)))
    (h0 : ∀ᵐ ω ∂D.π, G.toFun ω 0 = H.toFun ω 0) :
    BoundedCumulativeCutoffDictionary D G N where
  negYPath := C.negYPath
  negXPath := C.negXPath
  negDiagonalPath := C.negDiagonalPath
  negY_gradient := by
    filter_upwards [C.negY_gradient, hY, h0] with ω hC hGY hG0
    rw [hGY, hG0]
    exact hC
  negX_gradient := by
    filter_upwards [C.negX_gradient, hX, h0] with ω hC hGX hG0
    rw [hGX, hG0]
    exact hC
  negDiagonal_gradient := by
    filter_upwards [C.negDiagonal_gradient, hD, h0] with ω hC hGD hG0
    rw [hGD, hG0]
    exact hC

/-- The genuine fully covariant checkerboard-phase cumulative field.  It is
displayed separately from the unphased field above. -/
noncomputable def cumulativePhasedFaceField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : BoundedCovariantFaceField :=
  ComponentNormalized.toBoundedCovariantFaceField
    (cumulativeNormalizedPhaseField D hfinite N)

/-- Literal value formula for the phased cumulative field.  In particular, an
odd face evaluates the dyadic bands after the odd phase-anchor translation. -/
theorem cumulativePhasedFaceField_apply (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) (x : Lattice) :
    (cumulativePhasedFaceField D hfinite N).toFun ω x =
      ∑ n ∈ Finset.range (N + 1),
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
          (phaseIncrement x) x ω := rfl

/-- The same phase-anchor formula for an arbitrary actual marked family.  This
is evaluation only; no covariance is asserted without seed saturation. -/
noncomputable def normalizedPhaseValueAny {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  AEActualBandData.normalizedValue B (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

/-- On the canonical odd-face family this is literally the existing
`normalizedPhaseValue`. -/
theorem normalizedPhaseValueAny_eq_normalizedPhaseValue {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValueAny B σ x ω = normalizedPhaseValue B σ x ω := rfl

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
