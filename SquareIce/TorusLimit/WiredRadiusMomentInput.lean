import SquareIce.TorusLimit.WiredRadiusSignProjectivity

/-!
# Exact finite wired count moments and omitted-radius energy input

The uniform positively wired zero-winding law has exact fiber weight
`2 ^ card (FreeComponent ξ B)`. Tilting these weights by an additional
`q ^ card` therefore replaces the fiber weight by `(2*q) ^ card`. We prove
this identity for arbitrary absolute-profile events, its exponential
moment-generating-function form, and the exact polynomial count moments.
The literal seed-radius tail and `(R,L]` band are explicit special cases.

We also compare an omitted-event sign-band second moment with the exact event
probability when a uniform frozen-profile energy bound is supplied. This is a
finite-volume statement only. It does not assert a DKKLM radius tail, a
same-scale component-count exponential tail, full-plane component finiteness,
or any full-plane Gibbs identification.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option linter.constructorNameAsVariable false

local instance wiredRadiusMomentPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Number of sign-free positive-support components of an absolute profile
after the positive boundary has been wired. -/
def wiredFreeComponentCount {n : ℕ} [NeZero n] (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) : ℕ :=
  Fintype.card (FreeComponent ξ B)

/-- A crude deterministic finite-volume count bound, obtained by choosing a
representative positive-support vertex in every connected component.  It is
not the source's rooted, same-scale count estimate and is not uniform in `n`. -/
lemma wiredFreeComponentCount_le_card_vertices {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (ξ : NonnegativeTorusHeight n) :
    wiredFreeComponentCount B ξ ≤ Fintype.card (Vertex n) := by
  calc
    wiredFreeComponentCount B ξ ≤ Fintype.card (PositiveComponent ξ) := by
      unfold wiredFreeComponentCount
      exact Fintype.card_subtype_le _
    _ ≤ Fintype.card (positiveSupport ξ) := by
      apply Fintype.card_le_of_surjective
        (positiveSupportGraph ξ).connectedComponentMk
      intro c
      obtain ⟨u, hu⟩ := SimpleGraph.ConnectedComponent.nonempty_supp c
      exact ⟨u, hu⟩
    _ ≤ Fintype.card (Vertex n) := Fintype.card_subtype_le _

/-- The source bound `|χ_C| ≤ 2` gives a concrete frozen-profile energy
bound for any selection of the actual free components.  The dependence on the
finite torus volume is kept explicit. -/
lemma wiredSignSelection_energy_le_four_mul_card_vertices
    {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (ha : ∀ ξ c, |a ξ c| ≤ 2) (ξ : PositiveBoundaryProfile n B) :
    ComponentSigns.energy (s ξ) (a ξ) ≤
      4 * (Fintype.card (Vertex n) : ℝ) := by
  unfold ComponentSigns.energy
  calc
    (∑ c ∈ s ξ, a ξ c ^ 2) ≤ ∑ _c ∈ s ξ, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro c _hc
      have hlow : -2 ≤ a ξ c := neg_le_of_abs_le (ha ξ c)
      have hhigh : a ξ c ≤ 2 := le_of_abs_le (ha ξ c)
      nlinarith [sq_nonneg (a ξ c)]
    _ = 4 * ((s ξ).card : ℝ) := by simp [mul_comm]
    _ ≤ 4 * (wiredFreeComponentCount B ξ.1 : ℝ) := by
      gcongr
      exact_mod_cast Finset.card_le_card (Finset.subset_univ (s ξ))
    _ ≤ 4 * (Fintype.card (Vertex n) : ℝ) := by
      gcongr
      exact_mod_cast wiredFreeComponentCount_le_card_vertices B ξ.1

/-- Exponentially tilted observable version of the exact `2^k`-weighted wired
law. Only the numerator is tilted; the denominator is deliberately the
normalization of the actual, untilted square-ice measure. -/
theorem integral_positiveBoundaryZeroWinding_event_count_tilt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (q : ℝ) (A : NonnegativeTorusHeight n → Prop) [DecidablePred A] :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        q ^ wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then (2 * q) ^ wiredFreeComponentCount B ξ.1 else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => (if A ξ then (1 : ℝ) else 0) *
      q ^ wiredFreeComponentCount B ξ)]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hA : A ξ.1
  · simpa only [hA, if_true, one_mul, positiveBoundaryWeight,
      wiredFreeComponentCount] using
      (mul_pow (2 : ℝ) q (wiredFreeComponentCount B ξ.1)).symm
  · simp [hA]

/-- The exponential generating function of the actual finite-wired number of
free components. This is an identity, not a uniform-in-volume bound. -/
theorem integral_positiveBoundaryZeroWinding_count_mgf
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (t : ℝ) :
    (∫ ω, (Real.exp t) ^
        wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        (2 * Real.exp t) ^ wiredFreeComponentCount B ξ.1) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  have h := integral_positiveBoundaryZeroWinding_event_count_tilt n B
    (Real.exp t) (fun _ => True)
  simpa only [if_true, one_mul] using h

/-- The deterministic vertex-cardinality bound gives an unconditional, but
volume-dependent, estimate for every tilt `q ≥ 1`. -/
theorem integral_positiveBoundaryZeroWinding_count_tilt_le_card_vertices
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] {q : ℝ}
    (hq : 1 ≤ q) :
    (∫ ω, q ^ wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
        q ^ Fintype.card (Vertex n) := by
  calc
    _ ≤ ∫ _ω, q ^ Fintype.card (Vertex n)
        ∂positiveBoundaryZeroWindingMeasure n B := by
      apply integral_mono Integrable.of_finite (integrable_const _)
      intro ω
      exact pow_le_pow_right₀ hq
        (wiredFreeComponentCount_le_card_vertices B
          (positiveBoundaryAbsoluteHeight ω))
    _ = q ^ Fintype.card (Vertex n) := by simp

/-- Scalar-exponential form of `count_mgf`, using `exp(t*k) = exp(t)^k`. -/
theorem integral_positiveBoundaryZeroWinding_exp_count
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] (t : ℝ) :
    (∫ ω, Real.exp (t *
        (wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω) : ℝ))
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        (2 * Real.exp t) ^ wiredFreeComponentCount B ξ.1) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  have hexp (k : ℕ) : Real.exp (t * (k : ℝ)) = (Real.exp t) ^ k := by
    calc
      Real.exp (t * (k : ℝ)) = Real.exp ((k : ℝ) * t) := by congr 1; ring
      _ = (Real.exp t) ^ k := Real.exp_nat_mul t k
  simp_rw [hexp]
  exact integral_positiveBoundaryZeroWinding_count_mgf n B t

/-- Every polynomial moment of the finite-wired free-component count has an
exact weighted numerator on every absolute-profile event. -/
theorem integral_positiveBoundaryZeroWinding_event_count_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A] (p : ℕ) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω) : ℝ) ^ p
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then positiveBoundaryWeight ξ *
          (wiredFreeComponentCount B ξ.1 : ℝ) ^ p else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => (if A ξ then (1 : ℝ) else 0) *
      (wiredFreeComponentCount B ξ : ℝ) ^ p)]
  apply congrArg (fun z : ℝ => z /
    ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ)
  apply Finset.sum_congr rfl
  intro ξ _hξ
  by_cases hA : A ξ.1 <;> simp [hA]

/-- Exact free-component count tilt on the literal top-valued seed-radius
omitted tail. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_count_tilt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L q : ℝ) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        q ^ wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω)
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if AbsoluteComponentRadiusGt seed L ξ.1 then
          (2 * q) ^ wiredFreeComponentCount B ξ.1 else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  exact integral_positiveBoundaryZeroWinding_event_count_tilt n B q
    (AbsoluteComponentRadiusGt seed L)

/-- Exact free-component count moment on the literal finite `(R,L]` radius
stratum. -/
theorem integral_positiveBoundaryZeroWinding_radiusBand_count_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R L : ℝ) (p : ℕ) :
    (∫ ω, (if AbsoluteFiniteRadiusBand seed R L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredFreeComponentCount B (positiveBoundaryAbsoluteHeight ω) : ℝ) ^ p
      ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        if AbsoluteFiniteRadiusBand seed R L ξ.1 then positiveBoundaryWeight ξ *
          (wiredFreeComponentCount B ξ.1 : ℝ) ^ p else 0) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  exact integral_positiveBoundaryZeroWinding_event_count_moment n B
    (AbsoluteFiniteRadiusBand seed R L) p

/-- Uniform frozen-profile energy control converts an event-restricted sign
band second moment into exactly the corresponding event probability. The
proof compares the two proved wired numerators term by term. -/
theorem integral_positiveBoundaryZeroWinding_event_band_sq_le_mul_event
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (A : NonnegativeTorusHeight n → Prop) [DecidablePred A]
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B) (C : ℝ)
    (hC : ∀ ξ, ComponentSigns.energy (s ξ) (a ξ) ≤ C) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
      C * (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) := by
  rw [integral_positiveBoundaryZeroWinding_event_band_sq n B A s a,
    integral_positiveBoundaryZeroWinding_event n B A]
  have hZ : 0 < ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
    positiveBoundaryWeight_sum_pos_of_zeroWinding n B
  have hnum :
      (∑ ξ : PositiveBoundaryProfile n B,
        if A ξ.1 then positiveBoundaryWeight ξ *
          ComponentSigns.energy (s ξ) (a ξ) else 0) ≤
        C * ∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight A ξ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ _hξ
    by_cases hA : A ξ.1
    · simp only [hA, if_true, positiveBoundaryEventWeight]
      calc
        positiveBoundaryWeight ξ * ComponentSigns.energy (s ξ) (a ξ) ≤
            positiveBoundaryWeight ξ * C :=
          mul_le_mul_of_nonneg_left (hC ξ) (positiveBoundaryWeight_pos ξ).le
        _ = C * positiveBoundaryWeight ξ := mul_comm _ _
    · simp [hA, positiveBoundaryEventWeight]
  calc
    _ ≤ (C * ∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight A ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ :=
      div_le_div_of_nonneg_right hnum hZ.le
    _ = C * ((∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight A ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) := by
      ring

/-- Concrete condensed finite-band second-moment error on the literal
`(R,L]` seed-radius stratum, with the actual mapped band probability. -/
theorem integral_positiveBoundaryZeroWinding_radiusBand_band_sq_le_four_card
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (ha : ∀ ξ c, |a ξ c| ≤ 2) :
    (∫ ω, (if AbsoluteFiniteRadiusBand seed R L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (4 * (Fintype.card (Vertex n) : ℝ)) *
        (positiveBoundaryFiniteVolumeMeasure n B).real
          {ω | FiniteRadiusBandAt seed R L ω} := by
  rw [positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusBand n B seed R L,
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteFiniteRadiusBand seed R L)]
  exact integral_positiveBoundaryZeroWinding_event_band_sq_le_mul_event n B
    (AbsoluteFiniteRadiusBand seed R L) s a
      (4 * (Fintype.card (Vertex n) : ℝ))
      (wiredSignSelection_energy_le_four_mul_card_vertices s a ha)

/-- Omitted-radius sign-band second moment bounded by the actual mapped
finite-volume top-valued radius probability. A bound for that probability is
an external DKKLM input and is not assumed here. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B) (C : ℝ)
    (hC : ∀ ξ, ComponentSigns.energy (s ξ) (a ξ) ≤ C) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
      C * (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} := by
  rw [positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt n B seed L,
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteComponentRadiusGt seed L)]
  exact integral_positiveBoundaryZeroWinding_event_band_sq_le_mul_event n B
    (AbsoluteComponentRadiusGt seed L) s a C hC

/-- Concrete finite-volume omitted-radius second-moment estimate under the
same `|a| ≤ 2` coefficient convention as `|χ_C| ≤ 2` in the source. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le_four_card
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (ha : ∀ ξ c, |a ξ c| ≤ 2) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (4 * (Fintype.card (Vertex n) : ℝ)) *
        (positiveBoundaryFiniteVolumeMeasure n B).real
          {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} := by
  apply integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le n B
    seed L s a (4 * (Fintype.card (Vertex n) : ℝ))
  intro ξ
  exact wiredSignSelection_energy_le_four_mul_card_vertices s a ha ξ

/-- The same concrete estimate after insertion of any independently proved
bound `q` on the actual radius probability.  The factor `4 * card (Vertex n)`
is the exact remaining finite-volume loss, not a hidden uniformity claim. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le_four_card_of_tail_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (ha : ∀ ξ c, |a ξ c| ≤ 2) (q : ℝ)
    (hq : (positiveBoundaryFiniteVolumeMeasure n B).real
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤
        (4 * (Fintype.card (Vertex n) : ℝ)) * q := by
  exact (integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le_four_card
    n B seed L s a ha).trans
      (mul_le_mul_of_nonneg_left hq (by positivity))

/-- Explicit remaining tail gate: with a uniform frozen-profile energy bound
`C ≥ 0`, any proved bound `q` on the actual radius probability gives the same
bound, multiplied by `C`, for the omitted sign-band second moment. -/
theorem integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le_of_tail_le
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ)
    (s : WiredSignSelection n B) (a : WiredSignCoefficients n B)
    (C q : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ComponentSigns.energy (s ξ) (a ξ) ≤ C)
    (hq : (positiveBoundaryFiniteVolumeMeasure n B).real
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) *
        (wiredSignBand s a (wiredSignedProfileEquiv n B ω)) ^ 2
      ∂positiveBoundaryZeroWindingMeasure n B) ≤ C * q := by
  exact (integral_positiveBoundaryZeroWinding_radiusTail_band_sq_le n B
    seed L s a C hC).trans (mul_le_mul_of_nonneg_left hq hC0)

end
end SquareIce.TorusLimit
