import SquareIce.TorusLimit.DKKLMPolarMarkov

/-!
# Partial-circuit comparisons on the actual both-zero-winding carrier

This module separates the two probability steps in DKKLM (329)--(330).
The Markov step is the canonical polar-domain identity. The comparison
step is the cross-multiplied association inequality for two decreasing
events: a negative circuit and a negative boundary-edge event. Both are
kept explicit. No positive circuit lower bound (331) is asserted here.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- Cross-multiplied positive association conditioned on `Q` removes a
second decreasing conditioning event. This is the probability algebra in
(330), with every denominator retained. -/
theorem conditional_inter_le_of_conditional_association {α : Type*}
    (μ : PMF α) (Q C B : Set α)
    (hQ : 0 < μ.toOuterMeasure Q)
    (hQB : 0 < μ.toOuterMeasure (Q ∩ B))
    (hassoc : μ.toOuterMeasure (Q ∩ C) * μ.toOuterMeasure (Q ∩ B) ≤
      μ.toOuterMeasure Q * μ.toOuterMeasure (Q ∩ (C ∩ B))) :
    μ.toOuterMeasure (Q ∩ C) / μ.toOuterMeasure Q ≤
      μ.toOuterMeasure (Q ∩ (C ∩ B)) / μ.toOuterMeasure (Q ∩ B) := by
  have hfinite (S : Set α) : μ.toOuterMeasure S ≠ ∞ := by
    apply ne_of_lt
    calc
      μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ < ∞ := ENNReal.one_lt_top
  apply (ENNReal.div_le_iff_le_mul (Or.inl hQ.ne') (Or.inl (hfinite Q))).mpr
  rw [show μ.toOuterMeasure (Q ∩ (C ∩ B)) / μ.toOuterMeasure (Q ∩ B) *
      μ.toOuterMeasure Q =
    (μ.toOuterMeasure (Q ∩ (C ∩ B)) * μ.toOuterMeasure Q) /
      μ.toOuterMeasure (Q ∩ B) by
    simp only [div_eq_mul_inv, mul_assoc, mul_comm (μ.toOuterMeasure Q)]]
  refine (ENNReal.le_div_iff_mul_le
    (a := μ.toOuterMeasure (Q ∩ C)) (b := μ.toOuterMeasure (Q ∩ B))
    (c := μ.toOuterMeasure (Q ∩ (C ∩ B)) * μ.toOuterMeasure Q)
    (Or.inl hQB.ne') (Or.inl (hfinite (Q ∩ B)))).mpr ?_
  simpa only [mul_comm (μ.toOuterMeasure Q)] using hassoc

/-- The same conditional comparison after taking finite-measure real
values, as used by the ordered-pair decrement interfaces. -/
theorem measureReal_conditional_inter_le_of_conditional_association {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (Q C B : Set α)
    (hQ : 0 < μ.toOuterMeasure Q)
    (hQB : 0 < μ.toOuterMeasure (Q ∩ B))
    (hassoc : μ.toOuterMeasure (Q ∩ C) * μ.toOuterMeasure (Q ∩ B) ≤
      μ.toOuterMeasure Q * μ.toOuterMeasure (Q ∩ (C ∩ B))) :
    μ.toMeasure.real (Q ∩ C) / μ.toMeasure.real Q ≤
      μ.toMeasure.real (Q ∩ (C ∩ B)) / μ.toMeasure.real (Q ∩ B) := by
  have hfinite (S : Set α) : μ.toOuterMeasure S ≠ ∞ := by
    apply ne_of_lt
    calc
      μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ < ∞ := ENNReal.one_lt_top
  have hmeasure (S : Set α) : μ.toMeasure.real S = (μ.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  rw [hmeasure, hmeasure, hmeasure, hmeasure, ← ENNReal.toReal_div, ← ENNReal.toReal_div]
  apply ENNReal.toReal_mono (ENNReal.div_ne_top (hfinite _) hQB.ne')
  exact conditional_inter_le_of_conditional_association μ Q C B hQ hQB hassoc

/-- The exact polar Markov rewriting in (329), on the normalized actual
both-zero-winding auxiliary law. `Q` is the positive-boundary event and
`B` the negative-boundary event; their intersection is the canonical polar
boundary. -/
theorem zeroWindingPMF_polar_step_329 [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L))
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hPB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hPBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V)) :
    (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ (U ∩ V)) /
        (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V) =
      (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ U) /
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) := by
  rw [← hP] at hPB hPBV ⊢
  exact zeroWindingPMF_polar_conditional D c hc hU hV hPB hPBV

/-- The signed comparison in (330), still on the literal both-zero-winding
carrier. The hypothesis is positive association of the negative circuit
`U` and negative boundary event `B` in the law conditioned on `Q`. No
unconditioned-E8 association is silently substituted for this hypothesis. -/
theorem zeroWindingPMF_polar_step_330 [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (U Q B : Set (ZeroWindingState L))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B))) :
    (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
        (zeroWindingPMF L c hc).toOuterMeasure Q ≤
      (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ U) /
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) := by
  rw [show (Q ∩ B) ∩ U = Q ∩ (U ∩ B) by ext; simp only [Set.mem_inter_iff]; tauto]
  exact conditional_inter_le_of_conditional_association
    (zeroWindingPMF L c hc) Q U B hQ hQB hassoc

/-- The combined (329)--(330) comparison. The remaining left-hand side is
exactly the homogeneous-positive-boundary circuit probability for which
(331) requires a separate circuit estimate. -/
theorem zeroWindingPMF_polar_steps_329_330 [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L))
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B))) :
    (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
        (zeroWindingPMF L c hc).toOuterMeasure Q ≤
      (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ (U ∩ V)) /
        (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V) := by
  rw [zeroWindingPMF_polar_step_329 D c hc U Q B V hU hV hP hQB hQBV]
  exact zeroWindingPMF_polar_step_330 c hc U Q B hQ hQB hassoc

/-- The (329)--(330) comparison on one full exterior fibre. This uses the
canonical fibre form of the Markov identity and keeps its positive fibre
mass hypothesis. -/
theorem zeroWindingPMF_polar_fibre_steps_329_330 [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B : Set (ZeroWindingState L)) {a : ZeroWindingState L}
    (hU : IsPolarInteriorEvent D U) (hP : {b | PolarBoundary D b} = Q ∩ B)
    (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B))) :
    (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) /
        (zeroWindingPMF L c hc).toOuterMeasure Q ≤
      (zeroWindingPMF L c hc).toOuterMeasure (U ∩ polarExteriorFibre D a) /
        (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a) := by
  rw [zeroWindingPMF_polar_conditional_fibre D c hc hU ha hF, hP]
  exact zeroWindingPMF_polar_step_330 c hc U Q B hQ hQB hassoc

/-- Real-valued version of the full-exterior-fibre comparison, with the
same positive masses and both-zero association premise. -/
theorem zeroWindingPMF_measureReal_polar_fibre_steps_329_330 [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B : Set (ZeroWindingState L)) {a : ZeroWindingState L}
    (hU : IsPolarInteriorEvent D U) (hP : {b | PolarBoundary D b} = Q ∩ B)
    (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a))
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B))) :
    (zeroWindingPMF L c hc).toMeasure.real (Q ∩ U) /
        (zeroWindingPMF L c hc).toMeasure.real Q ≤
      (zeroWindingPMF L c hc).toMeasure.real (U ∩ polarExteriorFibre D a) /
        (zeroWindingPMF L c hc).toMeasure.real (polarExteriorFibre D a) := by
  let μ := zeroWindingPMF L c hc
  have hmeasure (S : Set (ZeroWindingState L)) :
      μ.toMeasure.real S = (μ.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite S).measurableSet]
  rw [hmeasure, hmeasure, hmeasure, hmeasure, ← ENNReal.toReal_div, ← ENNReal.toReal_div]
  apply ENNReal.toReal_mono
  · exact ENNReal.div_ne_top (by
      apply ne_of_lt
      calc
        μ.toOuterMeasure (U ∩ polarExteriorFibre D a) ≤ μ.toOuterMeasure Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
        _ < ∞ := ENNReal.one_lt_top) hF.ne'
  exact zeroWindingPMF_polar_fibre_steps_329_330 D c hc U Q B hU hP ha hF hQ hQB hassoc

/-- The same comparison on the original E8 law conditioned on the literal
`zeroWindingEvent`. Images under `includeZeroWinding` prevent accidentally
dropping either winding constraint. -/
theorem e8PMF_polar_steps_329_330_bothZero [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c)
    (U Q B V : Set (ZeroWindingState L))
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : {a | PolarBoundary D a} = Q ∩ B)
    (hQ : 0 < (zeroWindingPMF L c hc).toOuterMeasure Q)
    (hQB : 0 < (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B))
    (hQBV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ((Q ∩ B) ∩ V))
    (hassoc : (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ U) *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ B) ≤
      (zeroWindingPMF L c hc).toOuterMeasure Q *
        (zeroWindingPMF L c hc).toOuterMeasure (Q ∩ (U ∩ B))) :
    let μ := ((e8PMF L c hc).filter (zeroWindingEvent L)
      (zeroWindingEvent_meets_support L c hc)).toOuterMeasure
    μ (includeZeroWinding '' (Q ∩ U)) / μ (includeZeroWinding '' Q) ≤
      μ (includeZeroWinding '' ((Q ∩ B) ∩ (U ∩ V))) /
        μ (includeZeroWinding '' ((Q ∩ B) ∩ V)) := by
  dsimp only
  simp only [e8PMF_filter_zeroWindingEvent_image]
  exact zeroWindingPMF_polar_steps_329_330 D c hc U Q B V hU hV hP hQ hQB hQBV hassoc

end SquareIce.TorusLimit.DKKLMAuxiliary
