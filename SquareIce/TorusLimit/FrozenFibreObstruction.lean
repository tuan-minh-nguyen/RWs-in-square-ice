import SquareIce.TorusLimit.AdaptiveOrderedPairDecrement

/-!
# Frozen-fibre obstruction for the actual ordered-pair blocker

If an exterior resampling domain excludes the whole crossing rectangle, the
ordered crossing events are fixed on every exterior fibre.  On such a fibre
already charged with the next event and the remote event, the start-side
blocking inequality forces its constant to be nonpositive.  The same
obstruction holds pointwise for a stable adaptive exterior kernel.

This is a semantic restriction on where a positive local circuit estimate can
be used.  It proves no positive lower bound and no ordered-pair decrement.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FrozenFibreObstruction

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking

/-- An ordered crossing event is fixed on an exterior fibre whenever every
vertex of its crossing rectangle lies in the frozen exterior. -/
theorem torusOrderedCrossingEvent_exteriorStable_of_rectangle_disjoint
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (sign : ℤ) (m : ℕ)
    (hL : 48 * crossingN t + 1 < L)
    (hrect : ∀ z : Lattice, integerToPlane z ∈ crossingRectangle x (crossingN t) d → z ∉ D) :
    ZeroWindingExteriorStable D
      (torusOrderedCrossingEvent L x (crossingN t) d sign m) := by
  intro ω η hωη
  change HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x (crossingN t) d sign m ↔
    HasOrderedCrossingsOn (TorusSignedAgreementPath η) x (crossingN t) d sign m
  rw [torusHasOrderedCrossings_iff ω x d sign m hL,
    torusHasOrderedCrossings_iff η x d sign m hL]
  apply hasOrderedCrossings_congr
  intro z hz
  have h := hωη z (hrect z hz)
  simpa only [zeroWindingHeight_apply] using h.symm

/-- The actual adaptive start-side blocker is likewise fixed on a fibre when
its whole crossing rectangle is frozen. -/
theorem zeroWindingAdaptiveStartSideBlock_exteriorStable_of_rectangle_disjoint
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ)
    (hrect : ∀ z : Lattice, integerToPlane z ∈ crossingRectangle x (crossingN t) d → z ∉ D) :
    ZeroWindingExteriorStable D (zeroWindingAdaptiveStartSideBlock L x t d j) := by
  intro ω η hωη
  change adaptiveStartSideBlockData (normalizedHeight (periodicLift ω.1))
      x (crossingN t) d j ↔
    adaptiveStartSideBlockData (normalizedHeight (periodicLift η.1))
      x (crossingN t) d j
  apply adaptiveStartSideBlockData_congr
  intro z hz
  have h := hωη z (hrect z hz)
  simpa only [zeroWindingHeight_apply] using h.symm

/-- Pointwise form of the frozen-next obstruction.  Only the local inequality
at the charged fibre is needed; no inequality on any other fibre is assumed. -/
theorem delta_nonpos_of_fiberwise_block_at_of_exteriorStable_next
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : Set Lattice) (O N E B : Set (ZeroWindingEnvironment L)) (δ : ℝ)
    (hO : ZeroWindingExteriorStable D O) (hN : ZeroWindingExteriorStable D N)
    (hE : ZeroWindingExteriorStable D E) (hNO : N ⊆ O) (hBN : Disjoint B N)
    {ω : ZeroWindingEnvironment L} (hωN : ω ∈ N) (hωE : ω ∈ E)
    (hlocal : δ * (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real (O ∩ E) ≤
      (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real B) : δ ≤ 0 := by
  let κ := (zeroWindingExteriorConditionalLaw L D ω).toMeasure
  have hωO : ω ∈ O := hNO hωN
  have hOone : κ (O ∩ E) = 1 := by
    apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
    intro η hη
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw L D ω η hη
    exact ⟨(hO hrel).mp hωO, (hE hrel).mp hωE⟩
  have hBzero : κ B = 0 := by
    apply (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).2
    apply Set.disjoint_left.mpr
    intro η hη hηB
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw L D ω η hη
    have hηN : η ∈ N := (hN hrel).mp hωN
    exact Set.disjoint_left.mp hBN hηB hηN
  have hOreal : κ.real (O ∩ E) = 1 := by simp [Measure.real, hOone]
  have hBreal : κ.real B = 0 := by simp [Measure.real, hBzero]
  change δ * κ.real (O ∩ E) ≤ κ.real B at hlocal
  rw [hOreal, hBreal, mul_one] at hlocal
  exact hlocal

/-- On an actual fibre with the next ordered crossing and remote event frozen,
the canonical start-side local mass inequality cannot hold with positive
`δ`.  No existence of such a fibre is asserted here. -/
theorem delta_nonpos_of_startSideBlock_fiberwise_block_at_of_rectangle_disjoint
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E : Set (ZeroWindingEnvironment L)) (hL : 48 * crossingN t + 1 < L)
    (hrect : ∀ z : Lattice, integerToPlane z ∈ crossingRectangle x (crossingN t) d → z ∉ D)
    (hE : ZeroWindingExteriorStable D E) {ω : ZeroWindingEnvironment L}
    (hωN : ω ∈ torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1)))
    (hωE : ω ∈ E)
    (hlocal : δ * (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
      (zeroWindingExteriorConditionalLaw L D ω).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock L x t d j ∩ E)) : δ ≤ 0 := by
  apply delta_nonpos_of_fiberwise_block_at_of_exteriorStable_next D _ _ E _ δ
    (torusOrderedCrossingEvent_exteriorStable_of_rectangle_disjoint
      D x t d 1 (2 * j + 1) hL hrect)
    (torusOrderedCrossingEvent_exteriorStable_of_rectangle_disjoint
      D x t d 1 (2 * (j + 1)) hL hrect)
    hE _ (disjoint_zeroWindingAdaptiveStartSideBlock_inter_next x t d j E hL)
    hωN hωE hlocal
  intro η hη
  apply (torusHasOrderedCrossings_iff η x d 1 (2 * j + 1) hL).mpr
  apply HasOrderedCrossings.prefix (show 2 * j + 1 ≤ 2 * (j + 1) by omega)
  exact (torusHasOrderedCrossings_iff η x d 1 (2 * (j + 1)) hL).mp hη

/-- Stable adaptive-kernel form of the same actual obstruction.  The rectangle
must be exterior at the charged fibre, and the remote event must be stable on
that fibre.  The local inequality is required only at that fibre. -/
theorem delta_nonpos_of_stableAdaptive_startSideBlock_at_of_rectangle_disjoint
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)] {ι : Type*}
    (summary : ZeroWindingEnvironment L → ι) (domain : ι → Set Lattice)
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E : Set (ZeroWindingEnvironment L)) (hL : 48 * crossingN t + 1 < L)
    {ω : ZeroWindingEnvironment L}
    (hrect : ∀ z : Lattice, integerToPlane z ∈ crossingRectangle x (crossingN t) d →
      z ∉ domain (summary ω))
    (hE : ZeroWindingExteriorStable (domain (summary ω)) E)
    (hωN : ω ∈ torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1)))
    (hωE : ω ∈ E)
    (hlocal : δ * (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock L x t d j ∩ E)) : δ ≤ 0 := by
  apply delta_nonpos_of_startSideBlock_fiberwise_block_at_of_rectangle_disjoint
    (domain (summary ω)) x t d j δ E hL hrect hE hωN hωE
  rw [← adaptiveZeroWindingExteriorConditionalLaw_eq hτ ω]
  exact hlocal

end SquareIce.TorusLimit.FrozenFibreObstruction
