import SquareIce.TorusLimit.DKKLMPartialCircuitComparison

/-!
# Reduction of the partial-circuit estimate to its two probability inputs

This module keeps the both-zero association used in (330) and the
homogeneous-positive-boundary circuit lower bound used in (331) as explicit
hypotheses. It proves only the remaining probability algebra: those two
inputs give a lower bound for the polar conditional ratio, for a full
exterior fibre, and in the division-free form consumed by fibre-decrement
interfaces. No association theorem, positive circuit bound, or Lemma 19.4
is asserted here.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.CircuitBoundReduction

open InfiniteVolume

/-- Every event has finite outer measure under a probability mass function. -/
theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ∞ := by
  apply ne_of_lt
  calc
    μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := measure_mono (Set.subset_univ S)
    _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    _ < ∞ := ENNReal.one_lt_top

/-- Positive outer mass is positive real mass on a finite discrete carrier. -/
theorem pmf_measureReal_pos_of_toOuterMeasure_pos {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (S : Set α) (hS : 0 < μ.toOuterMeasure S) :
    0 < μ.toMeasure.real S := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite S).measurableSet]
  exact ENNReal.toReal_pos hS.ne' (pmf_toOuterMeasure_ne_top μ S)

/-- A conditional-ratio lower bound is exactly the corresponding
intersection lower bound when the conditioning mass is positive. -/
theorem le_measureReal_div_iff_mul_le {α : Type*} [MeasurableSpace α]
    (μ : PMF α) (Q C : Set α) (δ : ℝ) (hQ : 0 < μ.toMeasure.real Q) :
    δ ≤ μ.toMeasure.real (Q ∩ C) / μ.toMeasure.real Q ↔
      δ * μ.toMeasure.real Q ≤ μ.toMeasure.real (Q ∩ C) :=
  le_div_iff₀ hQ

/-- The exact (329)--(331) reduction on the normalized both-zero law.
`hassoc` is the still-unproved both-zero association input and `hcircuit`
is the still-unproved homogeneous circuit input; neither is derived here. -/
theorem zeroWindingPMF_polar_steps_329_331_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L)) (δ : ℝ≥0∞)
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
      (zeroWindingPMF L c hc).toOuterMeasure Q) :
    δ ≤ (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ (U ∩ V)) /
      (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V) :=
  hcircuit.trans (zeroWindingPMF_polar_steps_329_330
    D c hc U Q B V hU hV hP hQ hQB hQBV hassoc)

/-- Real-valued (329)--(331) reduction, retaining the same positive outer
mass hypotheses so no vanishing or infinite denominator is discarded. -/
theorem zeroWindingPMF_measureReal_polar_steps_329_331_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L)) (δ : ℝ)
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toMeasure.real (Q ∩ U) /
      (zeroWindingPMF L c hc).toMeasure.real Q) :
    δ ≤ (zeroWindingPMF L c hc).toMeasure.real ((Q ∩ B) ∩ (U ∩ V)) /
      (zeroWindingPMF L c hc).toMeasure.real ((Q ∩ B) ∩ V) := by
  let μ := zeroWindingPMF L c hc
  have hmeasure (S : Set (ZeroWindingState L)) :
      μ.toMeasure.real S = (μ.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  have hcompare : μ.toMeasure.real (Q ∩ U) / μ.toMeasure.real Q ≤
      μ.toMeasure.real ((Q ∩ B) ∩ (U ∩ V)) /
        μ.toMeasure.real ((Q ∩ B) ∩ V) := by
    rw [hmeasure, hmeasure, hmeasure, hmeasure, ← ENNReal.toReal_div,
      ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono
      (ENNReal.div_ne_top (pmf_toOuterMeasure_ne_top μ _) hQBV.ne')
      (zeroWindingPMF_polar_steps_329_330
        D c hc U Q B V hU hV hP hQ hQB hQBV hassoc)
  exact hcircuit.trans hcompare

/-- Division-free real form of the polar circuit lower bound. With the
conditioning event `(Q ∩ B) ∩ V` and protective event
`(Q ∩ B) ∩ (U ∩ V)`, this is exactly the local mass shape used by the
ordered-pair decrement interfaces. -/
theorem zeroWindingPMF_mul_measureReal_polar_le_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L)) (δ : ℝ)
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toMeasure.real (Q ∩ U) /
      (zeroWindingPMF L c hc).toMeasure.real Q) :
    δ * (zeroWindingPMF L c hc).toMeasure.real ((Q ∩ B) ∩ V) ≤
      (zeroWindingPMF L c hc).toMeasure.real ((Q ∩ B) ∩ (U ∩ V)) := by
  apply (le_div_iff₀ (pmf_measureReal_pos_of_toOuterMeasure_pos
    (zeroWindingPMF L c hc) ((Q ∩ B) ∩ V) hQBV)).mp
  exact zeroWindingPMF_measureReal_polar_steps_329_331_of_homogeneous_bound
    D c hc U Q B V δ hU hV hP hQ hQB hQBV hassoc hcircuit

/-- The same (329)--(331) reduction on one full exterior fibre. -/
theorem zeroWindingPMF_polar_fibre_steps_329_331_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B : Set (ZeroWindingState L)) {a : ZeroWindingState L} (δ : ℝ≥0∞)
    (hU : IsPolarInteriorEvent D U) (hP : {b | PolarBoundary D b} = Q ∩ B)
    (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
      (zeroWindingPMF L c hc).toOuterMeasure Q) :
    δ ≤ (zeroWindingPMF L c hc).toOuterMeasure (U ∩ polarExteriorFibre D a) /
      (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a) :=
  hcircuit.trans (zeroWindingPMF_polar_fibre_steps_329_330
    D c hc U Q B hU hP ha hF hQ hQB hassoc)

/-- Real-valued full-exterior-fibre form of the reduction. -/
theorem zeroWindingPMF_measureReal_polar_fibre_steps_329_331_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B : Set (ZeroWindingState L)) {a : ZeroWindingState L} (δ : ℝ)
    (hU : IsPolarInteriorEvent D U) (hP : {b | PolarBoundary D b} = Q ∩ B)
    (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toMeasure.real (Q ∩ U) /
      (zeroWindingPMF L c hc).toMeasure.real Q) :
    δ ≤ (zeroWindingPMF L c hc).toMeasure.real (U ∩ polarExteriorFibre D a) /
      (zeroWindingPMF L c hc).toMeasure.real (polarExteriorFibre D a) :=
  hcircuit.trans (zeroWindingPMF_measureReal_polar_fibre_steps_329_330
    D c hc U Q B hU hP ha hF hQ hQB hassoc)

/-- Division-free real circuit bound on every positive full exterior fibre. -/
theorem zeroWindingPMF_mul_measureReal_polar_fibre_le_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B : Set (ZeroWindingState L)) {a : ZeroWindingState L} (δ : ℝ)
    (hU : IsPolarInteriorEvent D U) (hP : {b | PolarBoundary D b} = Q ∩ B)
    (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toMeasure.real (Q ∩ U) /
      (zeroWindingPMF L c hc).toMeasure.real Q) :
    δ * (zeroWindingPMF L c hc).toMeasure.real (polarExteriorFibre D a) ≤
      (zeroWindingPMF L c hc).toMeasure.real (U ∩ polarExteriorFibre D a) := by
  apply (le_div_iff₀ (pmf_measureReal_pos_of_toOuterMeasure_pos
    (zeroWindingPMF L c hc) (polarExteriorFibre D a) hF)).mp
  exact zeroWindingPMF_measureReal_polar_fibre_steps_329_331_of_homogeneous_bound
    D c hc U Q B δ hU hP ha hF hQ hQB hassoc hcircuit

/-- The reduction on the original E8 PMF after literal both-zero-winding
conditioning. Images under `includeZeroWinding` retain both constraints. -/
theorem e8PMF_polar_steps_329_331_bothZero_of_homogeneous_bound [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L)) (δ : ℝ≥0∞)
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B)))
    (hcircuit : δ ≤ (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
      (zeroWindingPMF L c hc).toOuterMeasure Q) :
    let μ := ((e8PMF L c hc).filter (zeroWindingEvent L)
      (zeroWindingEvent_meets_support L c hc)).toOuterMeasure
    δ ≤ μ (includeZeroWinding '' ((Q ∩ B) ∩ (U ∩ V))) /
      μ (includeZeroWinding '' ((Q ∩ B) ∩ V)) := by
  dsimp only
  simp only [e8PMF_filter_zeroWindingEvent_image]
  exact zeroWindingPMF_polar_steps_329_331_of_homogeneous_bound
    D c hc U Q B V δ hU hV hP hQ hQB hQBV hassoc hcircuit

end SquareIce.TorusLimit.DKKLMAuxiliary.CircuitBoundReduction
