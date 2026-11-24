import SquareIce.Probability.DeterministicNaturalTimeGridRestriction

set_option maxHeartbeats 1000000

/-!
# Random initial-history compensators restricted to real-time grids

Wave 71 restricts a compensator which is deterministic in the path variable.
This module allows a genuinely random complex amplitude `A`, provided it is
measurable for the natural past at the initial grid time and integrable.  The
candidate is the separable process `C t z = A z * d t`, with an arbitrary
deterministic time profile `d`.

The initial-history hypothesis is the additional local workability condition:
every grid past contains the natural past at the grid's initial time.  Thus the
restriction is predictable without assuming grid predictability separately.
The supplied all-real-time compensated-product martingale is still an explicit
premise.  This constructs neither a square-ice compensator nor a mesh limit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.InitialMeasurableRandomCompensator

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- **Restriction of a random initial-history compensator.**  Let `A` be an
integrable complex random variable measurable for the natural past at
`s`, and let `d` be a deterministic complex time profile with `d s = 0`.
Suppose that `C t z = A z * d t` is predictable on all real times and that it
compensates the actual Hermitian corrected-path increment based at `s`.

On every deterministic grid `s + nδ`, the restriction is strongly predictable,
the compensated product is a martingale and Doob's grid covariation is exactly
`A z * d (s + nδ)` almost everywhere.  Randomness of `A` is retained: it is not
required to be constant in `z`.  At positive grid indices the proof uses only
initial-history measurability; all-real-time predictability is used at the
initial index.  No continuous bracket, covariance limit or tightness follows. -/
theorem initialMeasurable_randomCompensator_grid_restriction
    (A : QuenchedSpace → ℂ) (d : ℝ≥0 → ℂ) (i j : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (hds : d s = 0)
    (hA : StronglyMeasurable[jointCorrectedNaturalFiltration F ω start s] A)
    (hAint : Integrable A (independentQuenchedLaw ω start))
    (hCpred : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fun t z => A z * d t))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorIncrement F ω start s t z i *
        conj (realizedCorrectedVectorIncrement F ω start s t z j) - A z * d t)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start)) :
    IsStronglyPredictable (correctedGridFiltration F ω start s δ)
        (fun n z => A z * d (correctedGridTime s δ n)) ∧
      Martingale (fun n z =>
        correctedVectorWindowGrid F ω start s δ n z i *
          conj (correctedVectorWindowGrid F ω start s δ n z j) -
            A z * d (correctedGridTime s δ n))
        (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) ∧
      ∀ n : ℕ, continuousWindowGridCovariation i j F ω start s δ n =ᵐ[
        independentQuenchedLaw ω start]
          fun z => A z * d (correctedGridTime s δ n) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let G := correctedGridFiltration F ω start s δ
  let q := correctedGridTime s δ
  have hAG (n : ℕ) : StronglyMeasurable[G n] A := by
    apply hA.mono
    change N s ≤ N (q n)
    exact N.mono (by simp [q, correctedGridTime])
  have hpred : IsStronglyPredictable G (fun n z => A z * d (q n)) := by
    apply IsStronglyPredictable.of_measurable_add_one
    · exact hCpred.stronglyAdapted (q 0)
    · intro n
      exact (hAG n).mul_const (d (q (n + 1)))
  have hlaw : Martingale (fun n z =>
      correctedVectorWindowGrid F ω start s δ n z i *
        conj (correctedVectorWindowGrid F ω start s δ n z j) - A z * d (q n)) G P := by
    exact martingale_timeGrid (monotone_correctedGridTime s δ) hcomp
  have hC0 : ∀ z, A z * d s = 0 := by
    intro z
    rw [hds, mul_zero]
  have hCint : ∀ t, Integrable (fun z => A z * d t) P := by
    intro t
    exact hAint.mul_const (d t)
  refine ⟨hpred, hlaw, fun n => ?_⟩
  exact continuousWindowGridCovariation_eq_of_predictable_compensator
    (fun t z => A z * d t) i j F ω start s δ hC0 hCint hpred hcomp n

/-- Inverse-square normalization of the random initial-history restriction.
The random amplitude is not averaged or replaced by its expectation. -/
theorem normalizedContinuousWindowGridCovariation_eq_initialMeasurable_randomCompensator
    (b : ℝ) (A : QuenchedSpace → ℂ) (d : ℝ≥0 → ℂ) (i j : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s δ : ℝ≥0)
    (hds : d s = 0)
    (hA : StronglyMeasurable[jointCorrectedNaturalFiltration F ω start s] A)
    (hAint : Integrable A (independentQuenchedLaw ω start))
    (hCpred : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fun t z => A z * d t))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorIncrement F ω start s t z i *
        conj (realizedCorrectedVectorIncrement F ω start s t z j) - A z * d t)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start))
    (n : ℕ) :
    normalizedContinuousWindowGridCovariation b i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start]
        fun z => (b ^ 2)⁻¹ • (A z * d (correctedGridTime s δ n)) := by
  have h := (initialMeasurable_randomCompensator_grid_restriction
    A d i j F ω start s δ hds hA hAint hCpred hcomp).2.2 n
  filter_upwards [h] with z hz
  change (b ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z = _
  rw [hz]

end

end SquareIce.FullPlaneWalk.InitialMeasurableRandomCompensator
