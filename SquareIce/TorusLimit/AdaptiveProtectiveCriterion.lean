import SquareIce.TorusLimit.AdaptiveOrderedPairDecrement

/-!
# Exact support and counting criteria for adaptive protective fibres

The all-fibre premise of `AdaptiveOrderedPairDecrement` is not itself a local
circuit estimate.  This file gives two exact reformulations of that premise:
a support-only semantic check, and a finite counting ratio.  No positive
partial-circuit estimate or uniform decrement is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.AdaptiveProtectiveCriterion

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement

noncomputable section

/-- If a PMF charges the odd/remote event but none of its support lies in the
protective event, the fibre blocking inequality forces `δ ≤ 0`.  Unlike a
frozen-fibre test, this needs no exterior stability of either crossing event. -/
theorem delta_nonpos_of_pmf_support_odd_and_disjoint_block
    {α : Type*} [MeasurableSpace α] (μ : PMF α)
    (O E B : Set α) (δ : ℝ)
    (hOEmeas : MeasurableSet (O ∩ E)) (hBmeas : MeasurableSet B)
    (hsupport : ∃ η : α, η ∈ μ.support ∧ η ∈ O ∩ E)
    (hB : Disjoint μ.support B)
    (hlocal : δ * μ.toMeasure.real (O ∩ E) ≤ μ.toMeasure.real B) : δ ≤ 0 := by
  obtain ⟨η, hηsupport, hηOE⟩ := hsupport
  have hOEne : μ.toMeasure (O ∩ E) ≠ 0 := by
    intro hzero
    have hd := (μ.toMeasure_apply_eq_zero_iff hOEmeas).mp hzero
    exact Set.disjoint_left.mp hd hηsupport hηOE
  have hOEpos : 0 < μ.toMeasure.real (O ∩ E) :=
    ENNReal.toReal_pos hOEne (measure_ne_top _ _)
  have hBzero : μ.toMeasure B = 0 :=
    (μ.toMeasure_apply_eq_zero_iff hBmeas).mpr hB
  have hBreal : μ.toMeasure.real B = 0 := by simp [Measure.real, hBzero]
  rw [hBreal] at hlocal
  by_contra hδ
  have hδpos : 0 < δ := lt_of_not_ge hδ
  have := mul_pos hδpos hOEpos
  linarith

/-- A positive local blocking constant forces at least one protective support
point whenever the odd/remote event has support. -/
theorem exists_support_mem_block_of_pmf_block_of_pos
    {α : Type*} [MeasurableSpace α] (μ : PMF α)
    (O E B : Set α) (δ : ℝ) (hδ : 0 < δ)
    (hOEmeas : MeasurableSet (O ∩ E)) (hBmeas : MeasurableSet B)
    (hsupport : ∃ η : α, η ∈ μ.support ∧ η ∈ O ∩ E)
    (hlocal : δ * μ.toMeasure.real (O ∩ E) ≤ μ.toMeasure.real B) :
    ∃ ζ : α, ζ ∈ μ.support ∧ ζ ∈ B := by
  by_contra h
  have hB : Disjoint μ.support B := by
    apply Set.disjoint_left.mpr
    intro ζ hζsupport hζB
    exact h ⟨ζ, hζsupport, hζB⟩
  have hd := delta_nonpos_of_pmf_support_odd_and_disjoint_block
    μ O E B δ hOEmeas hBmeas hsupport hB hlocal
  exact (not_le_of_gt hδ) hd

/-- The outer measure of an event under uniform sampling in a relation fibre
is exactly the fraction of fibre elements satisfying the event. -/
theorem uniformRelationFiberLaw_toOuterMeasure_apply
    {α : Type*} [Fintype α] (r : α → α → Prop) (hrefl : ∀ x, r x x)
    (x : α) (S : Set α) :
    (uniformRelationFiberLaw r hrefl x).toOuterMeasure S =
      (Nat.card {y : RelationFiber r x // y.1 ∈ S} : ℝ≥0∞) /
        (Nat.card (RelationFiber r x) : ℝ≥0∞) := by
  classical
  let _ : Nonempty (RelationFiber r x) := ⟨⟨x, hrefl x⟩⟩
  rw [uniformRelationFiberLaw]
  change ((PMF.uniformOfFintype (RelationFiber r x)).map Subtype.val).toOuterMeasure S = _
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  have hcard : Nat.card ↥(Subtype.val ⁻¹' S : Set (RelationFiber r x)) =
      Nat.card {y : RelationFiber r x // y.1 ∈ S} :=
    Nat.card_congr (Equiv.refl _)
  simp only [← Nat.card_eq_fintype_card, hcard]

/-- Real-valued form of the exact relation-fibre counting ratio. -/
theorem uniformRelationFiberLaw_measureReal_apply
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (x : α) (S : Set α) :
    (uniformRelationFiberLaw r hrefl x).toMeasure.real S =
      (Nat.card {y : RelationFiber r x // y.1 ∈ S} : ℝ) /
        (Nat.card (RelationFiber r x) : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite S).measurableSet, uniformRelationFiberLaw_toOuterMeasure_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- On a uniform relation fibre, the local blocking inequality is equivalent
to its numerator-only counting inequality.  The common denominator is
strictly positive because the relation is reflexive. -/
theorem uniformRelationFiberLaw_blocking_iff_count
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x)
    (x : α) (O E B : Set α) (δ : ℝ) :
    δ * (uniformRelationFiberLaw r hrefl x).toMeasure.real (O ∩ E) ≤
        (uniformRelationFiberLaw r hrefl x).toMeasure.real B ↔
      δ * (Nat.card {y : RelationFiber r x // y.1 ∈ O ∩ E} : ℝ) ≤
        (Nat.card {y : RelationFiber r x // y.1 ∈ B} : ℝ) := by
  rw [uniformRelationFiberLaw_measureReal_apply, uniformRelationFiberLaw_measureReal_apply]
  let _ : Nonempty (RelationFiber r x) := ⟨⟨x, hrefl x⟩⟩
  have hNnat : 0 < Nat.card (RelationFiber r x) := Nat.card_pos
  have hN : (0 : ℝ) < (Nat.card (RelationFiber r x) : ℝ) := by exact_mod_cast hNnat
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right
    (a := δ * (Nat.card {y : RelationFiber r x // y.1 ∈ O ∩ E} : ℝ))
    (b := (Nat.card {y : RelationFiber r x // y.1 ∈ B} : ℝ)) hN

/-- The support criterion on an arbitrary fixed exterior zero-winding fibre.
No stability or frozen-next hypothesis is used. -/
theorem delta_nonpos_of_exterior_support_odd_and_no_block
    {n : ℕ} [NeZero n] (D : Set Lattice)
    (O E B : Set (ZeroWindingEnvironment n)) (δ : ℝ) (ω η : ZeroWindingEnvironment n)
    (hrel : SameZeroWindingExterior D η ω) (hηOE : η ∈ O ∩ E)
    (hB : ∀ ζ : ZeroWindingEnvironment n, SameZeroWindingExterior D ζ ω → ζ ∉ B)
    (hlocal : δ * (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real (O ∩ E) ≤
      (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real B) : δ ≤ 0 := by
  let μ := zeroWindingExteriorConditionalLaw n D ω
  refine delta_nonpos_of_pmf_support_odd_and_disjoint_block μ O E B δ
    MeasurableSet.of_discrete MeasurableSet.of_discrete ⟨η, ?_, hηOE⟩ ?_ hlocal
  · apply (μ.apply_pos_iff η).mp
    rw [zeroWindingExteriorConditionalLaw_apply, if_pos hrel]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · apply Set.disjoint_left.mpr
    intro ζ hζsupport hζB
    have hζrel := sameZeroWindingExterior_of_mem_support_conditionalLaw n D ω ζ hζsupport
    exact hB ζ (sameZeroWindingExterior_symm hζrel) hζB

/-- The support criterion on an arbitrary adaptive zero-winding fibre.  The
observation rule need not be stable and the next crossing need not be frozen. -/
theorem delta_nonpos_of_adaptive_support_odd_and_no_block
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (O E B : Set (ZeroWindingEnvironment n)) (δ : ℝ) (ω η : ZeroWindingEnvironment n)
    (hrel : SameAdaptiveZeroWindingExterior summary domain η ω) (hηOE : η ∈ O ∩ E)
    (hB : ∀ ζ : ZeroWindingEnvironment n,
      SameAdaptiveZeroWindingExterior summary domain ζ ω → ζ ∉ B)
    (hlocal : δ * (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (O ∩ E) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real B) : δ ≤ 0 := by
  let μ := adaptiveZeroWindingExteriorConditionalLaw summary domain ω
  refine delta_nonpos_of_pmf_support_odd_and_disjoint_block μ O E B δ
    MeasurableSet.of_discrete MeasurableSet.of_discrete ⟨η, ?_, hηOE⟩ ?_ hlocal
  · exact (μ.apply_pos_iff η).mp (adaptiveZeroWindingExteriorConditionalLaw_pos hrel)
  · apply Set.disjoint_left.mpr
    intro ζ hζsupport hζB
    have hζrel := sameAdaptiveZeroWindingExterior_of_mem_support hζsupport
    exact hB ζ (sameAdaptiveZeroWindingExterior_symm hζrel) hζB

/-- Consequence for every proposed adaptive explored fibre: with `δ > 0`, one
related odd/remote witness forces a related protective witness. -/
theorem exists_related_block_of_adaptive_block_of_pos
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (O E B : Set (ZeroWindingEnvironment n)) (δ : ℝ) (hδ : 0 < δ)
    (ω η : ZeroWindingEnvironment n)
    (hrel : SameAdaptiveZeroWindingExterior summary domain η ω) (hηOE : η ∈ O ∩ E)
    (hlocal : δ * (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (O ∩ E) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real B) :
    ∃ ζ : ZeroWindingEnvironment n,
      SameAdaptiveZeroWindingExterior summary domain ζ ω ∧ ζ ∈ B := by
  let μ := adaptiveZeroWindingExteriorConditionalLaw summary domain ω
  have hηsupport : η ∈ μ.support :=
    (μ.apply_pos_iff η).mp (adaptiveZeroWindingExteriorConditionalLaw_pos hrel)
  obtain ⟨ζ, hζsupport, hζB⟩ := exists_support_mem_block_of_pmf_block_of_pos
    μ O E B δ hδ MeasurableSet.of_discrete MeasurableSet.of_discrete
    ⟨η, hηsupport, hηOE⟩ hlocal
  have hζrel := sameAdaptiveZeroWindingExterior_of_mem_support hζsupport
  exact ⟨ζ, sameAdaptiveZeroWindingExterior_symm hζrel, hζB⟩

/-- The exact counting input for one actual adaptive exterior fibre. -/
theorem adaptiveExterior_blocking_iff_count
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω : ZeroWindingEnvironment n) (O E B : Set (ZeroWindingEnvironment n)) (δ : ℝ) :
    δ * (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (O ∩ E) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real B ↔
    δ * (Nat.card {η : AdaptiveZeroWindingExteriorFiber summary domain ω //
        η.1 ∈ O ∩ E} : ℝ) ≤
      (Nat.card {η : AdaptiveZeroWindingExteriorFiber summary domain ω //
        η.1 ∈ B} : ℝ) := by
  apply uniformRelationFiberLaw_blocking_iff_count

/-- The precise remaining counting input for the canonical start-side blocker
on every fixed exterior fibre.  This is an equivalence, not a proof that the
counting inequality holds and not a uniform decrement. -/
theorem startSideBlock_fiberwise_blocking_iff_count
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (D : Set Lattice) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) (δ : ℝ)
    (E : Set (ZeroWindingEnvironment n)) :
    (∀ ω : ZeroWindingEnvironment n,
      δ * (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real
          (torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E) ≤
        (zeroWindingExteriorConditionalLaw n D ω).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock n x t d j ∩ E)) ↔
    ∀ ω : ZeroWindingEnvironment n,
      δ * (Nat.card {η : ZeroWindingExteriorFiber D ω //
          η.1 ∈ torusOrderedCrossingEvent n x (crossingN t) d 1 (2 * j + 1) ∩ E} : ℝ) ≤
        (Nat.card {η : ZeroWindingExteriorFiber D ω //
          η.1 ∈ zeroWindingAdaptiveStartSideBlock n x t d j ∩ E} : ℝ) := by
  apply forall_congr'
  intro ω
  exact uniformRelationFiberLaw_blocking_iff_count
    (SameZeroWindingExterior D) (sameZeroWindingExterior_refl D) ω _ _ _ δ

end

end SquareIce.TorusLimit.AdaptiveProtectiveCriterion
