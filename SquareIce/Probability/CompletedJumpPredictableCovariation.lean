import SquareIce.Probability.PhysicalOccupationBracket
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Process.Predictable

set_option maxHeartbeats 1000000

/-!
# Normalized predictable Hermitian covariation at completed arrivals

The completed-arrival corrected process already has a diagonal square bracket.
This module constructs the full Hermitian predictable covariation between every
pair of coordinate processes by applying Doob's decomposition to the product
`Mᵢ * conj Mⱼ`.  The constructed process is genuinely predictable for the
original clock/choice-prefix filtration, starts at zero, is integrable, and its
subtraction from the product gives a martingale.

The diagonal is identified almost everywhere with the established
completed-arrival bracket, hence with one half of the accumulated physical
rate-two jump density.  Real inverse amplitude normalization gives the same
package for the normalized Hermitian products and retains the existing finite-
time `L²` bounds.

This is an arrival-indexed angle covariation.  It is not the unfinished
real-time natural-path bracket, a strong-predictability proof for Lebesgue
occupation in continuous time, a covariance limit, or a Whitt/FCLT application.
The almost-everywhere diagonal comparison is the usual `condExp` representative
statement; no pointwise representative is silently chosen.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

/-- Doob's predictable compensator of the actual completed-arrival Hermitian
product, for the original completed clock/choice filtration. -/
noncomputable def completedJumpHermitianCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  predictablePart (fun n z => completedJumpRawProcess i F ω start n z *
    conj (completedJumpRawProcess j F ω start n z))
    completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start)

/-- The compensated Hermitian product whose martingale property defines the
angle covariation. -/
noncomputable def completedJumpCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  fun n z => completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z) -
    completedJumpHermitianCovariation i j F ω start n z

/-- A real-amplitude normalized completed-arrival coordinate. -/
noncomputable def normalizedCompletedJumpPath
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  fun n z => a⁻¹ • completedJumpRawProcess i F ω start n z

/-- Inverse-square normalization of the constructed Hermitian covariation. -/
noncomputable def normalizedCompletedJumpHermitianCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  fun n z => (a ^ 2)⁻¹ • completedJumpHermitianCovariation i j F ω start n z

/-- The normalized Hermitian product minus its normalized predictable
compensator. -/
noncomputable def normalizedCompletedJumpCompensatedHermitianProduct
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  fun n z => normalizedCompletedJumpPath a i F ω start n z *
      conj (normalizedCompletedJumpPath a j F ω start n z) -
    normalizedCompletedJumpHermitianCovariation a i j F ω start n z

private lemma adapted_hermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (fun n z =>
      completedJumpRawProcess i F ω start n z *
        conj (completedJumpRawProcess j F ω start n z)) := by
  intro n
  exact (adapted_completedJumpRawProcess i F ω start n).mul
    (Complex.continuous_conj.comp_stronglyMeasurable
      (adapted_completedJumpRawProcess j F ω start n))

private lemma integrable_hermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    Integrable (fun z => completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hj : MemLp (completedJumpRawProcess j F ω start n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) :=
    memLp_completedJumpRawProcess j F ω start n
  have hjstar : MemLp (fun z => conj (completedJumpRawProcess j F ω start n z)) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    change MemLp (star (completedJumpRawProcess j F ω start n)) 2
      (dynkinQuenchedClockSkeletonLaw ω start)
    exact hj.star
  exact (memLp_completedJumpRawProcess i F ω start n).integrable_mul hjstar

private lemma martingale_ofReal_completedJumpCompensatedSquare
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (fun n z => (completedJumpCompensatedSquare i F ω start n z : ℂ))
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let ℱ := completedJumpFiltration
  have hreal := martingale_completedJumpCompensatedSquare i F ω start
  constructor
  · intro n
    exact Complex.continuous_ofReal.comp_stronglyMeasurable (hreal.stronglyAdapted n)
  · intro m n hmn
    have hcomm : (dynkinQuenchedClockSkeletonLaw ω start)[
        fun z => (completedJumpCompensatedSquare i F ω start n z : ℂ) |
          completedJumpFiltration m] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
        fun z => ((dynkinQuenchedClockSkeletonLaw ω start)[
          completedJumpCompensatedSquare i F ω start n | completedJumpFiltration m] z : ℂ) := by
      have hc := (Complex.ofRealCLM.comp_condExp_comm (m := ℱ m)
        (hreal.integrable n)).symm
      have hfun : (Complex.ofRealCLM ∘ completedJumpCompensatedSquare i F ω start n) =
          (fun z => (completedJumpCompensatedSquare i F ω start n z : ℂ)) := by
        funext z
        exact Complex.ofRealCLM_apply _
      rw [hfun] at hc
      filter_upwards [hc] with z hz
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using hz
    filter_upwards [hcomm, hreal.condExp_ae_eq hmn] with z hz hzm
    rw [hz, hzm]

@[simp] theorem completedJumpHermitianCovariation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpHermitianCovariation i j F ω start 0 z = 0 := by
  simp [completedJumpHermitianCovariation]

/-- The constructed covariation is predictable in Mathlib's literal predictable
sigma-algebra, not merely adapted. -/
theorem isStronglyPredictable_completedJumpHermitianCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    IsStronglyPredictable completedJumpFiltration
      (completedJumpHermitianCovariation i j F ω start) := by
  exact isPredictable_predictablePart

/-- Every finite-time covariation representative is integrable. -/
theorem integrable_completedJumpHermitianCovariation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    Integrable (completedJumpHermitianCovariation i j F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpHermitianCovariation predictablePart
  exact integrable_finsetSum' _ fun _ _ => integrable_condExp

/-- The full compensated coordinate-product process is a martingale. -/
theorem martingale_completedJumpCompensatedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (completedJumpCompensatedHermitianProduct i j F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpCompensatedHermitianProduct completedJumpHermitianCovariation
  have h := martingale_martingalePart (adapted_hermitianProduct i j F ω start)
    (integrable_hermitianProduct i j F ω start)
  change Martingale (fun n z => completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z) -
    predictablePart (fun n z => completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z))
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) n z)
    completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) at h
  exact h

@[simp] theorem completedJumpCompensatedHermitianProduct_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCompensatedHermitianProduct i j F ω start 0 z = 0 := by
  simp [completedJumpCompensatedHermitianProduct, completedJumpRawProcess]

/-- On the diagonal the new Hermitian compensator is the established physical
completed-arrival bracket, as an almost-everywhere statement about the
`condExp` representatives. -/
theorem completedJumpHermitianCovariation_diagonal_ae_eq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    completedJumpHermitianCovariation i i F ω start n =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => (completedJumpCumulativeBracket i F ω start n z : ℂ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let ℱ := completedJumpFiltration
  let M := completedJumpRawProcess i F ω start
  let A := completedJumpCumulativeBracket i F ω start
  let f : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ := fun n z =>
    (completedJumpCompensatedSquare i F ω start n z : ℂ)
  let g : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ := fun n z => (A n z : ℂ)
  let Q : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ := fun n z => M n z * conj (M n z)
  have hf : Martingale f ℱ P := martingale_ofReal_completedJumpCompensatedSquare i F ω start
  have hg : StronglyAdapted ℱ (fun n => g (n + 1)) := by
    intro n
    change StronglyMeasurable[completedJumpFiltration n]
      (fun z => ((completedJumpCumulativeBracket i F ω start (n + 1) z : ℝ) : ℂ))
    apply Complex.continuous_ofReal.comp_stronglyMeasurable
    unfold completedJumpCumulativeBracket
    apply Finset.stronglyMeasurable_sum
    intro k hk
    apply (stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
    exact completedJumpFiltration.mono (by
      have hk' := Finset.mem_range.mp hk
      omega)
  have hg0 : g 0 = 0 := by
    funext z
    simp [g, A]
  have hgint : ∀ n, Integrable (g n) P := by
    intro n
    simpa only [g, A, P, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp
        (integrable_completedJumpCumulativeBracket i F ω start n)
  have hdecomp : Q = f + g := by
    funext n z
    simp only [Pi.add_apply]
    change M n z * conj (M n z) =
      (((Complex.normSq (M n z) - A n z : ℝ) : ℂ)) + (A n z : ℂ)
    rw [Complex.mul_conj]
    push_cast
    ring
  change predictablePart Q ℱ P n =ᵐ[P] g n
  rw [hdecomp]
  exact predictablePart_add_ae_eq hf hg hg0 hgint n

/-- The diagonal is one half of the accumulated literal rate-two physical jump
bracket density. -/
theorem completedJumpHermitianCovariation_diagonal_ae_eq_half_sum_physical
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    completedJumpHermitianCovariation i i F ω start n =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => (((∑ k ∈ Finset.range n,
        (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z : ℝ)) : ℂ) := by
  filter_upwards [completedJumpHermitianCovariation_diagonal_ae_eq i F ω start n] with z hz
  rw [hz]
  congr 1
  unfold completedJumpCumulativeBracket
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [physicalJumpBracketDensity_eq_two_completed]
  ring

/-- Real amplitude normalization preserves the completed-arrival martingale. -/
theorem martingale_normalizedCompletedJumpPath
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (normalizedCompletedJumpPath a i F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  change Martingale (a⁻¹ • completedJumpRawProcess i F ω start)
    completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start)
  exact (martingale_completedJumpRawProcess i F ω start).smul a⁻¹

/-- The normalized coordinate retains the finite-time `L²` input. -/
theorem memLp_normalizedCompletedJumpPath_two
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    MemLp (normalizedCompletedJumpPath a i F ω start n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  change MemLp (a⁻¹ • completedJumpRawProcess i F ω start n) 2
    (dynkinQuenchedClockSkeletonLaw ω start)
  exact (memLp_completedJumpRawProcess i F ω start n).const_smul a⁻¹

@[simp] theorem normalizedCompletedJumpHermitianCovariation_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    normalizedCompletedJumpHermitianCovariation a i j F ω start 0 z = 0 := by
  simp [normalizedCompletedJumpHermitianCovariation]

/-- The normalized covariation remains strongly predictable. -/
theorem isStronglyPredictable_normalizedCompletedJumpHermitianCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    IsStronglyPredictable completedJumpFiltration
      (normalizedCompletedJumpHermitianCovariation a i j F ω start) := by
  apply IsStronglyPredictable.of_measurable_add_one
  · change StronglyMeasurable[completedJumpFiltration 0]
      (fun z => (a ^ 2)⁻¹ • completedJumpHermitianCovariation i j F ω start 0 z)
    simp only [completedJumpHermitianCovariation_zero, smul_zero]
    exact stronglyMeasurable_const
  · intro n
    change StronglyMeasurable[completedJumpFiltration n]
      (fun z => (a ^ 2)⁻¹ • completedJumpHermitianCovariation i j F ω start (n + 1) z)
    have hs := (isStronglyPredictable_completedJumpHermitianCovariation
      i j F ω start).measurable_add_one n |>.const_smul (a ^ 2)⁻¹
    rw [Pi.smul_def] at hs
    exact hs

/-- The normalized finite-time covariation is integrable. -/
theorem integrable_normalizedCompletedJumpHermitianCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    Integrable (normalizedCompletedJumpHermitianCovariation a i j F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  change Integrable ((a ^ 2)⁻¹ • completedJumpHermitianCovariation i j F ω start n)
    (dynkinQuenchedClockSkeletonLaw ω start)
  exact (integrable_completedJumpHermitianCovariation i j F ω start n).smul (a ^ 2)⁻¹

private lemma normalized_hermitianProduct_apply
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    normalizedCompletedJumpPath a i F ω start n z *
        conj (normalizedCompletedJumpPath a j F ω start n z) =
      (a ^ 2)⁻¹ • (completedJumpRawProcess i F ω start n z *
        conj (completedJumpRawProcess j F ω start n z)) := by
  change (((a⁻¹ : ℝ) : ℂ) * completedJumpRawProcess i F ω start n z) *
      conj (((a⁻¹ : ℝ) : ℂ) * completedJumpRawProcess j F ω start n z) = _
  rw [map_mul, Complex.conj_ofReal]
  simp only [RCLike.real_smul_eq_coe_mul, Complex.ofReal_inv]
  rw [← inv_pow]
  push_cast
  ring_nf
  ac_rfl

/-- The normalized compensated coordinate product is a martingale.  This is
not an expectation identity: it is the same process-level `Martingale`
predicate required by a predictable angle covariation. -/
theorem martingale_normalizedCompletedJumpCompensatedHermitianProduct
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (normalizedCompletedJumpCompensatedHermitianProduct a i j F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  have heq : normalizedCompletedJumpCompensatedHermitianProduct a i j F ω start =
      (a ^ 2)⁻¹ • completedJumpCompensatedHermitianProduct i j F ω start := by
    funext n z
    simp only [normalizedCompletedJumpCompensatedHermitianProduct,
      normalizedCompletedJumpHermitianCovariation,
      completedJumpCompensatedHermitianProduct, Pi.smul_apply, smul_sub]
    rw [normalized_hermitianProduct_apply]
  rw [heq]
  exact (martingale_completedJumpCompensatedHermitianProduct
    i j F ω start).smul (a ^ 2)⁻¹

@[simp] theorem normalizedCompletedJumpCompensatedHermitianProduct_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    normalizedCompletedJumpCompensatedHermitianProduct a i j F ω start 0 z = 0 := by
  simp [normalizedCompletedJumpCompensatedHermitianProduct,
    normalizedCompletedJumpPath, completedJumpRawProcess]

/-- The normalized diagonal remains the normalized established physical
completed-arrival bracket. -/
theorem normalizedCompletedJumpHermitianCovariation_diagonal_ae_eq
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    normalizedCompletedJumpHermitianCovariation a i i F ω start n =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => (((a ^ 2)⁻¹ * completedJumpCumulativeBracket i F ω start n z : ℝ) : ℂ) := by
  filter_upwards [completedJumpHermitianCovariation_diagonal_ae_eq i F ω start n] with z hz
  simp only [normalizedCompletedJumpHermitianCovariation, RCLike.real_smul_eq_coe_mul]
  rw [hz]
  push_cast
  ac_rfl

end

end SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
