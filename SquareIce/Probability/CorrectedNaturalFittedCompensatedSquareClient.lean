import SquareIce.Probability.CorrectedNaturalFittedCompensatedSquare
import SquareIce.Probability.PhysicalOccupationFittedIncrementClient
import SquareIce.Probability.CorrectedNaturalPredictableOccupationClient
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Initial-defect and nonzero-stratum clients of the fitted compensated square

The initial client substitutes the exact positive remaining-current occupation
minus the first completed value's squared norm.  The second evaluates the
compensated-square decomposition on the actual zero-arrival good stratum.  Its
value is elapsed time times twice the genuine outgoing physical jump energy;
when that energy and time are positive, the occupation contribution is proved
strictly positive.  No residual term is set to zero.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquareClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrementClient
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare

/-- The initial compensated-square increment retains the exact positive current
occupation and negative first-completed-square term. -/
theorem condExp_initial_normSq_increment_sub_occupation_eq_current_sub_firstSquare
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (t : ℝ≥0) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    let C := physicalCurrentResidueCorrection i F ω start
    P[fun z => Complex.normSq (D 0 t z i) - (A t z - A 0 z) | N 0] =ᵐ[P]
      fun z => P[C t | N 0] z -
        P[fun w => currentJumpPhysicalBracketOccupation i F ω start 0 w -
          Complex.normSq (completedJumpRawProcess i F ω start 1 w) | N 0] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  have hmain := condExp_normSq_increment_sub_occupationVersion_eq_projectedDefect
    i F ω start A hAadapt hAversion (show (0 : ℝ≥0) ≤ t from bot_le)
  have hzero := condExp_congr_ae (m := N 0)
    (physicalCurrentResidueCorrection_zero_ae_eq_current_sub_normSq i F ω start)
  change P[fun z => Complex.normSq (D 0 t z i) - (A t z - A 0 z) | N 0] =ᵐ[P]
    fun z => P[C t | N 0] z - P[C 0 | N 0] z at hmain
  filter_upwards [hmain, hzero] with z hz hzeroz
  rw [hz, hzeroz]

/-- On the actual initial zero-arrival stratum, removing the compensated square
and its projected full defect from the coordinate square leaves exactly the
predictable physical occupation.  The client returns the martingale and all
fixed-time integrability witnesses as well, so the displayed evaluation is not
an isolated algebraic toy. -/
theorem exists_predictable_fittedSquare_initialStratum_nonzero
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (t : ℝ≥0) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i F ω start) A ∧
      Martingale (fittedCompensatedSquareProcess i F ω start A)
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) ∧
      (∀ u, Integrable (fittedCompensatedSquareProcess i F ω start A u)
        (independentQuenchedLaw ω start)) ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start, z ∈ goodRealTimeStratum t 0 →
        Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) -
            fittedCompensatedSquareProcess i F ω start A t z -
            jointNaturalCurrentResidueProjection i F ω start t z =
          (t : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start) ∧
        (0 < t → 0 < initialPhysicalJumpSecondMoment i F ω start →
          0 < Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) -
            fittedCompensatedSquareProcess i F ω start A t z -
            jointNaturalCurrentResidueProjection i F ω start t z) := by
  obtain ⟨A, hApred, _hAversion, hKint, hKmart, _hincrement, hreg⟩ :=
    exists_predictable_regular_fittedCompensatedSquare R
  refine ⟨A, hApred, hKmart, hKint, ?_⟩
  filter_upwards [hreg] with z hz hzstratum
  rcases hz with ⟨hAll, _hcontinuous, _hzero, _hmonotone, _hlocal,
    _hvariation, _hcap, _hnorm⟩
  have hA : A t z = (t : ℝ) *
      (2 * initialPhysicalJumpSecondMoment i F ω start) :=
    predictableOccupationVersion_eq_initialStratum_of_consistent hAll hzstratum
  have hdecomp :
      Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) -
          fittedCompensatedSquareProcess i F ω start A t z -
          jointNaturalCurrentResidueProjection i F ω start t z = A t z := by
    unfold fittedCompensatedSquareProcess
    ring
  refine ⟨hdecomp.trans hA, ?_⟩
  intro ht henergy
  rw [hdecomp, hA]
  have htreal : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  positivity

/-- The concrete diagonal zero-corrector model has two allowed unit jumps of
mass one half.  Its initial outgoing energy on either axis is exactly one half;
the raw walk has not been deleted with the corrector. -/
theorem diagonal_initialPhysicalJumpSecondMoment
    (i : Axis) (start : Lattice) :
    initialPhysicalJumpSecondMoment i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start = 1 / 2 := by
  fin_cases i <;>
    rw [initialPhysicalJumpSecondMoment, PMF.integral_eq_sum] <;>
    rw [Fintype.sum_prod_type] <;>
    simp only [Fintype.sum_bool, Fin.sum_univ_two] <;>
    norm_num [initialPhysicalCorrectedJump, exitVisibilityZeroObservable,
      exitVisibilityDiagonalEnvironment, currentRate, currentForwardRate,
      currentBackwardRate, InfiniteVolume.arrow, SquareIce.arrowOfHeight,
      SquareIce.diagonalHeight, spatialJump, latticeCoordinate, InfiniteVolume.step,
      Complex.normSq_apply]

/-- Unit-time concrete client: on the zero-arrival stratum, the occupation
contribution remaining after subtracting the compensated square and projected
full defect is exactly one, hence strictly positive.  Prefix reconstruction is
still an explicit premise; no nonzero-corrector claim is made. -/
theorem exists_diagonal_fittedSquare_unitInitialStratum
    {i : Axis} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start) A ∧
      Martingale (fittedCompensatedSquareProcess i
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A)
        (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        z ∈ goodRealTimeStratum 1 0 →
          Complex.normSq (realizedCorrectedVectorProcess
              exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 z i) -
              fittedCompensatedSquareProcess i exitVisibilityZeroObservable
                exitVisibilityDiagonalEnvironment start A 1 z -
              jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
                exitVisibilityDiagonalEnvironment start 1 z = 1 ∧
          0 < Complex.normSq (realizedCorrectedVectorProcess
              exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 z i) -
            fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A 1 z -
            jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z := by
  obtain ⟨A, hApred, _hKmart, _hKint, hEval⟩ :=
    exists_predictable_fittedSquare_initialStratum_nonzero R 1
  refine ⟨A, hApred, _hKmart, ?_⟩
  filter_upwards [hEval] with z hz hzstratum
  have hvalue := (hz hzstratum).1
  have hpositive := (hz hzstratum).2 (by norm_num)
    (by rw [diagonal_initialPhysicalJumpSecondMoment]; norm_num)
  rw [diagonal_initialPhysicalJumpSecondMoment] at hvalue
  norm_num at hvalue
  exact ⟨hvalue, hpositive⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquareClient
