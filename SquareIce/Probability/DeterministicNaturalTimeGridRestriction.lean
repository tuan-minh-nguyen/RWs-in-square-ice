import SquareIce.Probability.ContinuousNaturalTimeGridCovariation

set_option maxHeartbeats 1000000

/-!
# Deterministic all-real-time compensators restricted to native grids

Continuous-time predictability alone does not imply predictability after
restriction to a coarse deterministic grid: the continuous predictable
sigma-algebra can retain infinitesimal-past information forgotten by the grid.
This module proves the restriction theorem in the explicitly bounded case of a
candidate which is deterministic in the path variable but may vary arbitrarily
with real time.

For such a candidate, sampled predictability is proved, the supplied
all-real-time compensated-product martingale is restricted by deterministic
time sampling, and Doob uniqueness identifies the native grid covariation at
every grid index.  No mesh limit, continuous bracket construction, tightness or
FCLT is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.DeterministicNaturalTimeGridRestriction

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- **Restriction of a deterministic all-real-time compensator.**  Let `c` be
an arbitrary complex function of real time.  Suppose `z ↦ c t` is predictable
for the joint natural real-time filtration and compensates the actual Hermitian
product of the corrected-path increment based at `s`.  If `c s = 0`, then on
every equally spaced deterministic grid:

* the restriction is strongly predictable (the proof uses determinism at every
  positive grid index, not a sampled-predictability premise);
* the original compensated-product law restricts to an exact grid martingale;
* the constructed Doob grid covariation equals `c (s+nδ)` almost everywhere.

The function `c` is allowed to be nonconstant in time.  The theorem does not
construct such a compensator for square ice and says nothing off the grid. -/
theorem deterministic_predictable_compensator_grid_restriction
    (c : ℝ≥0 → ℂ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (hcs : c s = 0)
    (hCpred : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fun t (_z : QuenchedSpace) => c t))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorIncrement F ω start s t z i *
        conj (realizedCorrectedVectorIncrement F ω start s t z j) - c t)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start)) :
    IsStronglyPredictable (correctedGridFiltration F ω start s δ)
        (fun n (_z : QuenchedSpace) => c (correctedGridTime s δ n)) ∧
      Martingale (fun n z =>
        correctedVectorWindowGrid F ω start s δ n z i *
          conj (correctedVectorWindowGrid F ω start s δ n z j) -
            c (correctedGridTime s δ n))
        (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) ∧
      ∀ n : ℕ, continuousWindowGridCovariation i j F ω start s δ n =ᵐ[
        independentQuenchedLaw ω start] fun _z => c (correctedGridTime s δ n) := by
  let P := independentQuenchedLaw ω start
  let G := correctedGridFiltration F ω start s δ
  let q := correctedGridTime s δ
  have hpred : IsStronglyPredictable G (fun n (_z : QuenchedSpace) => c (q n)) := by
    apply IsStronglyPredictable.of_measurable_add_one
    · exact hCpred.stronglyAdapted (q 0)
    · intro n
      exact stronglyMeasurable_const
  have hlaw : Martingale (fun n z =>
      correctedVectorWindowGrid F ω start s δ n z i *
        conj (correctedVectorWindowGrid F ω start s δ n z j) - c (q n)) G P := by
    exact martingale_timeGrid (monotone_correctedGridTime s δ) hcomp
  refine ⟨hpred, hlaw, fun n => ?_⟩
  exact continuousWindowGridCovariation_eq_of_predictable_compensator
    (fun t (_z : QuenchedSpace) => c t) i j F ω start s δ
    (fun _z => hcs) (fun t => integrable_const (c t)) hpred hcomp n

/-- Inverse-square normalization of deterministic grid restriction.  The actual
normalized Doob covariation is identified with the same normalization of the
supplied deterministic candidate. -/
theorem normalizedContinuousWindowGridCovariation_eq_deterministic_compensator
    (a : ℝ) (c : ℝ≥0 → ℂ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (hcs : c s = 0)
    (hCpred : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fun t (_z : QuenchedSpace) => c t))
    (hcomp : Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorIncrement F ω start s t z i *
        conj (realizedCorrectedVectorIncrement F ω start s t z j) - c t)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start))
    (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start]
        fun _z => (a ^ 2)⁻¹ • c (correctedGridTime s δ n) := by
  have h := (deterministic_predictable_compensator_grid_restriction
    c i j F ω start s δ hcs hCpred hcomp).2.2 n
  filter_upwards [h] with z hz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z = _
  rw [hz]

end

end SquareIce.FullPlaneWalk.DeterministicNaturalTimeGridRestriction
