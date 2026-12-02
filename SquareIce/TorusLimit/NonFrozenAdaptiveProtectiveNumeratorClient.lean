import SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumerator
import SquareIce.TorusLimit.ExposedDomainStabilityObstruction

set_option warningAsError true

/-!
# Native non-frozen adaptive protective numerator

On the stable period-64 top-path observation cell, the flat state and the
two-defect state belong to one actual adaptive exterior fibre. The next even
crossing is not frozen on that fibre. The flat state nevertheless belongs to
the concrete start-side blocker and to the frozen top-path remote slot. Its
exact positive fibre-atom mass therefore supplies the local ordered-pair
numerator inequality on this fibre.

This is one non-frozen supported fibre, not an all-fibre estimate and not a
volume-uniform positive coefficient.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumeratorClient

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumerator

noncomputable section

local instance flatBlockStateNonemptyClient : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨flatBlockState⟩

/-- The exact flat-atom coefficient in the stable two-defect adaptive fibre. -/
noncomputable def topPathFlatProtectiveDelta : ℝ :=
  ((adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
    twoDefectState) flatBlockState).toReal

/-- The coefficient is strictly positive, using the actual adaptive relation
between the flat and two-defect states. -/
theorem topPathFlatProtectiveDelta_pos : 0 < topPathFlatProtectiveDelta := by
  exact adaptiveExterior_atom_toReal_pos_of_related topPathSummary topPathDomain
    twoDefectState flatBlockState sameAdaptive_topPath_flat_twoDefect

/-- Explicit inverse-fibre formula for the local coefficient. No lower bound
uniform in the fibre cardinality is claimed. -/
theorem topPathFlatProtectiveDelta_eq_inv_card :
    topPathFlatProtectiveDelta =
      (Fintype.card (AdaptiveZeroWindingExteriorFiber topPathSummary topPathDomain
        flatBlockState) : ℝ)⁻¹ := by
  exact adaptiveExterior_atom_toReal_eq_inv_card_of_related
    topPathSummary topPathDomain twoDefectState flatBlockState
    sameAdaptive_topPath_flat_twoDefect

/-- The actual local numerator input for the first ordered-pair decrement,
with the frozen top-path cell retained as a nontrivial remote slot. This is
the previously missing inequality, rather than merely protective support or
strict positivity of the protective event. -/
theorem topPathFlatProtectiveDelta_hlocal :
    topPathFlatProtectiveDelta *
        (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
          twoDefectState).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
            {ω | topPathPresent ω}) ≤
      (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          {ω | topPathPresent ω}) := by
  apply adaptiveExterior_atom_mul_measureReal_le_of_mem
    topPathSummary topPathDomain
    (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1)
    {ω | topPathPresent ω}
    (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0)
    twoDefectState flatBlockState
  exact ⟨flatBlockState_mem_zeroWindingAdaptiveStartSideBlock,
    topPathPresent_flatBlockState⟩

/-- The local numerator itself is strictly positive. In particular the ordered
odd/remote denominator is nonzero, so the preceding inequality is not a
zero-denominator artefact. -/
theorem topPathFlatProtectiveDelta_numerator_pos :
    0 < topPathFlatProtectiveDelta *
      (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
          {ω | topPathPresent ω}) := by
  let κ := adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
    twoDefectState
  let E : Set (ZeroWindingEnvironment 64) := {ω | topPathPresent ω}
  let B : Set (ZeroWindingEnvironment 64) :=
    zeroWindingAdaptiveStartSideBlock 64 0 8 0 0
  have hη : flatBlockState ∈ B ∩ E :=
    ⟨flatBlockState_mem_zeroWindingAdaptiveStartSideBlock,
      topPathPresent_flatBlockState⟩
  have hle : topPathFlatProtectiveDelta ≤ κ.toMeasure.real (B ∩ E) := by
    have hbound := pmf_toReal_apply_mul_measureReal_le_of_mem
      κ Set.univ (B ∩ E) flatBlockState hη
    simpa [topPathFlatProtectiveDelta, κ] using hbound
  have hB : 0 < κ.toMeasure.real (B ∩ E) :=
    topPathFlatProtectiveDelta_pos.trans_le hle
  have hsub : B ∩ E ⊆ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ E := by
    simpa [B, E] using
      (zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter
        0 8 0 0 E (by norm_num [crossingN]))
  have hO : 0 < κ.toMeasure.real
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ E) :=
    hB.trans_le (measureReal_mono hsub)
  exact mul_pos topPathFlatProtectiveDelta_pos hO

end

end SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumeratorClient
