import SquareIce.Probability.CompletedJumpPredictableCovariation

set_option maxHeartbeats 1000000

/-!
# Real predictable covariation at completed arrivals

This module exposes literal real coordinate products of the completed-arrival
corrected process.  An observation `L : ℂ →L[ℝ] ℝ` is arbitrary, so
`Complex.reCLM` and `Complex.imCLM` give all four real coordinate covariations
of a complex coordinate.  Doob decomposition constructs the compensator of the
product of two real observed coordinates.  It is strongly predictable,
integrable and zero at time zero, and the compensated product is a martingale.
Real amplitude normalization preserves the same package and the proved `L²`
inputs.

As with the Hermitian module, the index is the completed-arrival index.  These
are not continuous natural-time Whitt brackets, occupation integrals,
covariance limits or FCLT statements.  The physical diagonal density comparison
is in `CompletedJumpPredictableCovariation`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.RealPredictableCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation

/-- A real continuous linear observation of an actual complex corrected
completed-arrival coordinate. -/
noncomputable def completedJumpRealCoordinate
    (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  fun n z => L (completedJumpRawProcess i F ω start n z)

/-- Doob's predictable covariation of two real observed coordinates. -/
noncomputable def completedJumpRealCovariation
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  predictablePart (fun n z => completedJumpRealCoordinate L i F ω start n z *
    completedJumpRealCoordinate K j F ω start n z)
    completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start)

/-- The real product minus its predictable covariation. -/
noncomputable def completedJumpCompensatedRealProduct
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  fun n z => completedJumpRealCoordinate L i F ω start n z *
      completedJumpRealCoordinate K j F ω start n z -
    completedJumpRealCovariation L K i j F ω start n z

/-- Inverse-square amplitude normalization of real covariation. -/
noncomputable def normalizedCompletedJumpRealCovariation
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  fun n z => (a ^ 2)⁻¹ • completedJumpRealCovariation L K i j F ω start n z

/-- The normalized product of real observations of the normalized complex
coordinates, minus its normalized predictable covariation. -/
noncomputable def normalizedCompletedJumpCompensatedRealProduct
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  fun n z => L (normalizedCompletedJumpPath a i F ω start n z) *
      K (normalizedCompletedJumpPath a j F ω start n z) -
    normalizedCompletedJumpRealCovariation a L K i j F ω start n z

private lemma memLp_clm_completedJumpRawProcess
    (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    MemLp (completedJumpRealCoordinate L i F ω start n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hM := memLp_completedJumpRawProcess i F ω start n
  apply MemLp.of_le (hM.const_smul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hM.1)
  filter_upwards with z
  change ‖L (completedJumpRawProcess i F ω start n z)‖ ≤
    ‖(‖L‖ • completedJumpRawProcess i F ω start n z)‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact L.le_opNorm _

/-- Every continuous real linear observation is itself a martingale. -/
theorem martingale_completedJumpRealCoordinate
    (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (completedJumpRealCoordinate L i F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hM := martingale_completedJumpRawProcess i F ω start
  constructor
  · intro n
    exact L.continuous.comp_stronglyMeasurable
      (adapted_completedJumpRawProcess i F ω start n)
  · intro m n hmn
    have hc := L.comp_condExp_comm (μ := dynkinQuenchedClockSkeletonLaw ω start)
      (m := completedJumpFiltration m) (hM.integrable n)
    have hfun : (L ∘ completedJumpRawProcess i F ω start n) =
        completedJumpRealCoordinate L i F ω start n := rfl
    rw [hfun] at hc
    filter_upwards [hc, hM.condExp_ae_eq hmn] with z hz hzm
    simp only [Function.comp_apply] at hz
    rw [← hz, hzm]
    rfl

/-- Real continuous linear observations inherit the finite-time `L²` input. -/
theorem memLp_completedJumpRealCoordinate_two
    (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    MemLp (completedJumpRealCoordinate L i F ω start n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) :=
  memLp_clm_completedJumpRawProcess L i F ω start n

private lemma adapted_realProduct
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (fun n z =>
      completedJumpRealCoordinate L i F ω start n z *
        completedJumpRealCoordinate K j F ω start n z) := by
  intro n
  exact (L.continuous.comp_stronglyMeasurable
    (adapted_completedJumpRawProcess i F ω start n)).mul
    (K.continuous.comp_stronglyMeasurable
      (adapted_completedJumpRawProcess j F ω start n))

private lemma integrable_realProduct
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (fun z => completedJumpRealCoordinate L i F ω start n z *
      completedJumpRealCoordinate K j F ω start n z)
      (dynkinQuenchedClockSkeletonLaw ω start) :=
  (memLp_clm_completedJumpRawProcess L i F ω start n).integrable_mul
    (memLp_clm_completedJumpRawProcess K j F ω start n)

@[simp] theorem completedJumpRealCovariation_zero
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpRealCovariation L K i j F ω start 0 z = 0 := by
  simp [completedJumpRealCovariation]

/-- Literal strong predictability of real-coordinate covariation. -/
theorem isStronglyPredictable_completedJumpRealCovariation
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    IsStronglyPredictable completedJumpFiltration
      (completedJumpRealCovariation L K i j F ω start) := by
  exact isPredictable_predictablePart

/-- Finite-time integrability of real-coordinate covariation. -/
theorem integrable_completedJumpRealCovariation
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (completedJumpRealCovariation L K i j F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpRealCovariation predictablePart
  exact integrable_finsetSum' _ fun _ _ => integrable_condExp

/-- The real compensated coordinate product is a martingale. -/
theorem martingale_completedJumpCompensatedRealProduct
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (completedJumpCompensatedRealProduct L K i j F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpCompensatedRealProduct completedJumpRealCovariation
  have h := martingale_martingalePart (adapted_realProduct L K i j F ω start)
    (integrable_realProduct L K i j F ω start)
  change Martingale (fun n z => completedJumpRealCoordinate L i F ω start n z *
      completedJumpRealCoordinate K j F ω start n z -
    predictablePart (fun n z => completedJumpRealCoordinate L i F ω start n z *
      completedJumpRealCoordinate K j F ω start n z)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) n z)
    completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) at h
  exact h

@[simp] theorem completedJumpCompensatedRealProduct_zero
    (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCompensatedRealProduct L K i j F ω start 0 z = 0 := by
  simp [completedJumpCompensatedRealProduct, completedJumpRealCoordinate,
    completedJumpRawProcess]

/-- A real observation of a normalized coordinate remains a martingale. -/
theorem martingale_normalizedCompletedJumpRealCoordinate
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (fun n z => L (normalizedCompletedJumpPath a i F ω start n z))
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  have heq : (fun n z => L (normalizedCompletedJumpPath a i F ω start n z)) =
      a⁻¹ • completedJumpRealCoordinate L i F ω start := by
    funext n z
    change L (a⁻¹ • completedJumpRawProcess i F ω start n z) =
      a⁻¹ • L (completedJumpRawProcess i F ω start n z)
    exact L.map_smul _ _
  rw [heq]
  exact (martingale_completedJumpRealCoordinate L i F ω start).smul a⁻¹

/-- Real observations of normalized coordinates retain the `L²` input. -/
theorem memLp_normalizedCompletedJumpRealCoordinate_two
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    MemLp (fun z => L (normalizedCompletedJumpPath a i F ω start n z)) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hM := memLp_normalizedCompletedJumpPath_two a i F ω start n
  apply MemLp.of_le (hM.const_smul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hM.1)
  filter_upwards with z
  change ‖L (normalizedCompletedJumpPath a i F ω start n z)‖ ≤
    ‖(‖L‖ • normalizedCompletedJumpPath a i F ω start n z)‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact L.le_opNorm _

@[simp] theorem normalizedCompletedJumpRealCovariation_zero
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    normalizedCompletedJumpRealCovariation a L K i j F ω start 0 z = 0 := by
  simp [normalizedCompletedJumpRealCovariation]

/-- Inverse-square normalization preserves strong predictability. -/
theorem isStronglyPredictable_normalizedCompletedJumpRealCovariation
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    IsStronglyPredictable completedJumpFiltration
      (normalizedCompletedJumpRealCovariation a L K i j F ω start) := by
  apply IsStronglyPredictable.of_measurable_add_one
  · change StronglyMeasurable[completedJumpFiltration 0]
      (fun z => (a ^ 2)⁻¹ • completedJumpRealCovariation L K i j F ω start 0 z)
    simp only [completedJumpRealCovariation_zero, smul_zero]
    exact stronglyMeasurable_const
  · intro n
    change StronglyMeasurable[completedJumpFiltration n]
      (fun z => (a ^ 2)⁻¹ • completedJumpRealCovariation L K i j F ω start (n + 1) z)
    have hs := (isStronglyPredictable_completedJumpRealCovariation
      L K i j F ω start).measurable_add_one n |>.const_smul (a ^ 2)⁻¹
    rw [Pi.smul_def] at hs
    exact hs

/-- Inverse-square normalization preserves finite-time integrability. -/
theorem integrable_normalizedCompletedJumpRealCovariation
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (normalizedCompletedJumpRealCovariation a L K i j F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  change Integrable ((a ^ 2)⁻¹ • completedJumpRealCovariation L K i j F ω start n)
    (dynkinQuenchedClockSkeletonLaw ω start)
  exact (integrable_completedJumpRealCovariation L K i j F ω start n).smul (a ^ 2)⁻¹

private lemma normalized_realProduct_apply
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    L (normalizedCompletedJumpPath a i F ω start n z) *
        K (normalizedCompletedJumpPath a j F ω start n z) =
      (a ^ 2)⁻¹ • (completedJumpRealCoordinate L i F ω start n z *
        completedJumpRealCoordinate K j F ω start n z) := by
  simp only [normalizedCompletedJumpPath, completedJumpRealCoordinate, map_smul,
    smul_eq_mul]
  rw [← inv_pow]
  ring

/-- The normalized real compensated coordinate product is a martingale. -/
theorem martingale_normalizedCompletedJumpCompensatedRealProduct
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (normalizedCompletedJumpCompensatedRealProduct a L K i j F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  have heq : normalizedCompletedJumpCompensatedRealProduct a L K i j F ω start =
      (a ^ 2)⁻¹ • completedJumpCompensatedRealProduct L K i j F ω start := by
    funext n z
    simp only [normalizedCompletedJumpCompensatedRealProduct,
      normalizedCompletedJumpRealCovariation,
      completedJumpCompensatedRealProduct, Pi.smul_apply, smul_sub]
    rw [normalized_realProduct_apply]
  rw [heq]
  exact (martingale_completedJumpCompensatedRealProduct
    L K i j F ω start).smul (a ^ 2)⁻¹

@[simp] theorem normalizedCompletedJumpCompensatedRealProduct_zero
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    normalizedCompletedJumpCompensatedRealProduct a L K i j F ω start 0 z = 0 := by
  simp [normalizedCompletedJumpCompensatedRealProduct,
    normalizedCompletedJumpPath, completedJumpRawProcess]

end

end SquareIce.FullPlaneWalk.CompletedArrival.RealPredictableCovariation
