import SquareIce.TorusLimit.DCHLRRLogConversion

/-!
# Centred DCHLRR comparisons for actual zero-winding heights

The raw second moment used in `DCHLRRLogConversion` is identified here with
an explicitly centred second moment.  The identification uses only reversal
invariance; it does not add a sign model or identify balanced and zero-winding
laws.  The sourced analytic estimate remains the explicit hypothesis
`PositiveLogTorusDCHLRRInput`.

The final theorem transports the resulting centred bounds to a supplied
zero-winding weak cluster.  It is not a conditional-fibre estimate or a Gibbs
limit identification.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The signed descended-height increment before squaring. -/
def torusHeightFirstFunction (n : ℕ) (ω : IceEnvironment n)
    (u v : Vertex n) : ℝ :=
  ((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ)

/-- The exact uniform first moment on the zero-winding torus sector. -/
noncomputable def torusHeightFirstAverage (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) : ℝ :=
  (∑ ω : ZeroWindingEnvironment n, torusHeightFirstFunction n ω.1 u v) /
    Fintype.card (ZeroWindingEnvironment n)

/-- Global reversal negates a descended-height increment, with no change of
representative or winding sector. -/
theorem torusHeightFirstFunction_reverse (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (u v : Vertex n) :
    torusHeightFirstFunction n (reverse ω) u v =
      -torusHeightFirstFunction n ω u v := by
  simp [torusHeightFirstFunction, torusHeight, vertexRep,
    periodicLift_reverse, normalizedHeight_reverse]
  ring

/-- Reindexing the uniform zero-winding sum by global reversal makes every
height-difference mean vanish. -/
theorem torusHeightFirstAverage_eq_zero (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) :
    torusHeightFirstAverage n u v = 0 := by
  let f : ZeroWindingEnvironment n → ℝ := fun ω =>
    torusHeightFirstFunction n ω.1 u v
  have hchange := Equiv.sum_comp (zeroWindingReverseEquiv n) f
  have hneg : (∑ ω, f (zeroWindingReverseEquiv n ω)) = -∑ ω, f ω := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    exact torusHeightFirstFunction_reverse n ω.1 u v
  have hz : (∑ ω, f ω) = 0 := by
    rw [hneg] at hchange
    linarith
  exact div_eq_zero_iff.mpr (Or.inl hz)

/-- The finite average as an integral under the native zero-winding law. -/
theorem torusHeightSecondAverage_eq_integral (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) :
    torusHeightSecondAverage n u v =
      ∫ ω : ZeroWindingEnvironment n, torusHeightSecondFunction n ω.1 u v
        ∂zeroWindingMeasure n := by
  unfold torusHeightSecondAverage zeroWindingMeasure
  rw [integral_uniformPmfMeasure]

/-- The second moment about the actual finite-uniform mean, rather than about
an externally postulated centre. -/
noncomputable def torusHeightCenteredSecondAverage (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) : ℝ :=
  (∑ ω : ZeroWindingEnvironment n,
    (torusHeightFirstFunction n ω.1 u v - torusHeightFirstAverage n u v) ^ 2) /
    Fintype.card (ZeroWindingEnvironment n)

/-- On zero winding the explicitly centred and raw second moments coincide. -/
theorem torusHeightCenteredSecondAverage_eq_raw (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n) :
    torusHeightCenteredSecondAverage n u v = torusHeightSecondAverage n u v := by
  simp only [torusHeightCenteredSecondAverage, torusHeightFirstAverage_eq_zero,
    sub_zero, torusHeightFirstFunction, torusHeightSecondAverage,
    torusHeightSecondFunction]

/-- The sourced positive-logarithm input therefore bounds the literal centred
finite-torus second moment, with the same constant as the raw conversion. -/
theorem torusHeightCenteredSecondAverage_regularized_of_dchlrr
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
        (u v : Vertex n),
        K⁻¹ * Real.log (1 + (torusL1Distance n u v : ℝ)) ≤
          torusHeightCenteredSecondAverage n u v ∧
        torusHeightCenteredSecondAverage n u v ≤
          K * Real.log (1 + (torusL1Distance n u v : ℝ)) := by
  obtain ⟨K, hK, h⟩ := torusHeightSecondAverage_regularized_of_dchlrr hinput
  exact ⟨K, hK, fun n _ _ u v => by
    simpa only [torusHeightCenteredSecondAverage_eq_raw] using h n u v⟩

/-- A full-plane second moment centred by its own integral under an arbitrary
cylinder law. -/
noncomputable def centeredHeightSecondMoment (μ : Measure Environment)
    (x y : Lattice) : ℝ :=
  ∫ ω, (heightDifferenceFunction x y ω -
    ∫ v, heightDifferenceFunction x y v ∂μ) ^ 2 ∂μ

/-- Reversal invariance identifies the full-plane centred and raw moments. -/
theorem centeredHeightSecondMoment_eq_raw {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ) (x y : Lattice) :
    centeredHeightSecondMoment μ x y = heightSecondMoment μ x y := by
  simp only [centeredHeightSecondMoment, integral_heightDifference_eq_zero hrev,
    sub_zero, heightSecondMoment, heightSecondFunction]

/-- Conditional on the sourced torus estimate, the same regularized-logarithm
bounds hold for the genuinely centred moment at a zero-winding weak cluster.
The weak-limit and analytic premises remain distinct and explicit. -/
theorem zeroWinding_log_centeredHeightSecondMoment_of_dchlrr_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ centeredHeightSecondMoment (π : Measure Environment) x y ∧
        centeredHeightSecondMoment (π : Measure Environment) x y ≤
          K * logL1Distance x y := by
  obtain ⟨K, hK, h⟩ :=
    zeroWinding_log_height_variance_of_dchlrr_of_cluster hφ hlim hinput
  refine ⟨K, hK, fun x y => ?_⟩
  rw [centeredHeightSecondMoment_eq_raw
    (measurePreserving_reverse_of_zeroWinding_cluster hlim) x y]
  exact h x y

end
end SquareIce.TorusLimit
