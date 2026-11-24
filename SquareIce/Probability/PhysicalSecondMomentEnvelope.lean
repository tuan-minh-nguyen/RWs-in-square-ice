import SquareIce.Probability.JointNormalizedMeshCovariation
import SquareIce.Probability.NormalizedContinuousTimeMaximal
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation

set_option maxHeartbeats 1000000

/-!
# Terminal corrected moments from physical occupation and the unfinished residue

The positive-time second-moment identity contains the literal unfinished
self/cross residue.  This module estimates that residue by Cauchy--Schwarz,
using the already proved uniform second-moment envelope for the unfinished
one-jump correction.  The first-arrival value is then compared with the
continuous corrected value through their exact almost-everywhere decomposition.

The resulting quadratic inequality is solved, rather than turned into a new
assumption on the terminal moment.  Thus a bound on physical occupation and
outgoing current density yields a terminal corrected second-moment bound.
The explicit energy cap for the physical density makes this bound linear in
time.  Summing the two coordinates supplies the terminal-moment input to the
existing continuous-time interval corridor.

This is an integrated bracket/residue estimate.  It does not identify a
normalized pathwise bracket, prove a modulus estimate, establish `J₁`
tightness, remove the spatial corrector, or prove `qip` or `thm:main`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.JointHermitianCovariation
open SquareIce.InfiniteVolume.StationaryCellTrial

/-- The completed value has second moment at most twice the continuous value
plus twice the uniform unfinished-correction envelope.  The proof uses only
`V = M + R` almost everywhere and the elementary square-of-a-sum estimate. -/
theorem integral_normSq_firstArrival_le_two_add_two_unfinishedBound
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) ≤
      2 * (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) +
      2 * unfinishedJumpL2Bound F := by
  let P := independentQuenchedLaw ω start
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := realizedUnfinishedCorrection i F ω start s
  let V := fun z : QuenchedSpace => continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)
  have hM : MemLp M 2 P := memLp_completedJumpRawProcess_firstArrivalAfter_two_independent
    i F ω start s
  have hR : MemLp R 2 P := memLp_realizedUnfinishedCorrection_two i F ω start s
  have hV : MemLp V 2 P := memLp_realizedContinuousCorrectedProcess_two i F ω start s
  have hMi : Integrable (fun z => Complex.normSq (M z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hM.integrable_norm_pow (by norm_num)
  have hRi : Integrable (fun z => Complex.normSq (R z)) P :=
    integrable_normSq_realizedUnfinishedCorrection i F ω start s
  have hVi : Integrable (fun z => Complex.normSq (V z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hV.integrable_norm_pow (by norm_num)
  have hdecomp := (stopped_continuous_process_ae_eq_completed_add_unfinished i F ω start s).symm
  change (fun z => V z) =ᵐ[P] (fun z => M z + R z) at hdecomp
  have hpoint : (fun z => Complex.normSq (M z)) ≤ᵐ[P]
      (fun z => 2 * Complex.normSq (V z) + 2 * Complex.normSq (R z)) := by
    filter_upwards [hdecomp] with z hz
    have heq : M z = V z - R z := by exact eq_sub_of_add_eq hz.symm
    rw [heq]
    have hnorm : ‖V z - R z‖ ≤ ‖V z‖ + ‖R z‖ := norm_sub_le _ _
    have hsquare : ‖V z - R z‖ ^ 2 ≤ (‖V z‖ + ‖R z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hnorm
    simp only [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖V z‖ - ‖R z‖)]
  have hRle : (∫ z, Complex.normSq (R z) ∂P) ≤ unfinishedJumpL2Bound F :=
    integral_normSq_realizedUnfinishedCorrection_pos_le i F ω start hs
  calc
    (∫ z, Complex.normSq (M z) ∂P) ≤
        ∫ z, (2 * Complex.normSq (V z) + 2 * Complex.normSq (R z)) ∂P :=
      integral_mono_ae hMi ((hVi.const_mul 2).add (hRi.const_mul 2)) hpoint
    _ = 2 * (∫ z, Complex.normSq (V z) ∂P) +
        2 * (∫ z, Complex.normSq (R z) ∂P) := by
      rw [integral_add (hVi.const_mul 2) (hRi.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ z, Complex.normSq (V z) ∂P) + 2 * unfinishedJumpL2Bound F :=
      add_le_add_right (mul_le_mul_of_nonneg_left hRle
        (show (0 : ℝ) ≤ 2 by norm_num)) _

/-- Absolute expectation of the literal unfinished self/cross residue.  The
constant is the existing positive-time `L²` envelope, not a new corrector or
stationarity assumption. -/
theorem abs_integral_unfinishedResidue_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    |∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z)
        ∂independentQuenchedLaw ω start| ≤
      unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) *
          unfinishedJumpL2Bound F) := by
  let P := independentQuenchedLaw ω start
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := realizedUnfinishedCorrection i F ω start s
  let E := fun z => 2 * (M z * conj (R z)).re
  have hM : MemLp M 2 P := memLp_completedJumpRawProcess_firstArrivalAfter_two_independent
    i F ω start s
  have hR : MemLp R 2 P := memLp_realizedUnfinishedCorrection_two i F ω start s
  have hMi : Integrable (fun z => Complex.normSq (M z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hM.integrable_norm_pow (by norm_num)
  have hRi : Integrable (fun z => Complex.normSq (R z)) P :=
    integrable_normSq_realizedUnfinishedCorrection i F ω start s
  have hRstar : MemLp (fun z => conj (R z)) 2 P := by
    change MemLp (star R) 2 P
    exact hR.star
  have hprod : Integrable (fun z => M z * conj (R z)) P := hM.integrable_mul hRstar
  have hE : Integrable E P := hprod.re.const_mul 2
  have hA0 : 0 ≤ᵐ[P] (fun z => 4 * Complex.normSq (M z)) :=
    ae_of_all _ (fun z => mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have hB0 : 0 ≤ᵐ[P] (fun z => Complex.normSq (R z)) :=
    ae_of_all _ (fun z => Complex.normSq_nonneg _)
  have hpoint : ∀ᵐ z ∂P, |E z| ≤
      Real.sqrt (4 * Complex.normSq (M z)) * Real.sqrt (Complex.normSq (R z)) := by
    filter_upwards with z
    have hre : |(M z * conj (R z)).re| ≤ ‖M z‖ * ‖R z‖ := by
      calc
        |(M z * conj (R z)).re| ≤ ‖M z * conj (R z)‖ := Complex.abs_re_le_norm _
        _ = ‖M z‖ * ‖R z‖ := by rw [norm_mul, Complex.norm_conj]
    have hsqrt : Real.sqrt (4 * Complex.normSq (M z)) *
        Real.sqrt (Complex.normSq (R z)) = 2 * (‖M z‖ * ‖R z‖) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg (M z)), Real.sqrt_sq (norm_nonneg (R z))]
      norm_num
      ring
    rw [hsqrt]
    calc
      |E z| = 2 * |(M z * conj (R z)).re| := by
        dsimp only [E]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (‖M z‖ * ‖R z‖) := mul_le_mul_of_nonneg_left hre (by norm_num)
  have hcs := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := P) (e := E) (A := fun z => 4 * Complex.normSq (M z))
    (B := fun z => Complex.normSq (R z)) (hMi.const_mul 4) hRi hA0 hB0 hpoint
  have hcs' : |∫ z, E z ∂P| ≤
      2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂P) *
        Real.sqrt (∫ z, Complex.normSq (R z) ∂P) := by
    have hAInt : (∫ z, 4 * Complex.normSq (M z) ∂P) =
        4 * ∫ z, Complex.normSq (M z) ∂P := integral_const_mul _ _
    rw [hAInt] at hcs
    rw [show Real.sqrt (4 * ∫ z, Complex.normSq (M z) ∂P) =
      2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂P) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num] at hcs
    exact hcs
  have hsplit : (∫ z, unfinishedSecondMomentResidue (M z) (R z) ∂P) =
      (∫ z, Complex.normSq (R z) ∂P) + ∫ z, E z ∂P := by
    unfold unfinishedSecondMomentResidue
    exact integral_add hRi hE
  change |∫ z, unfinishedSecondMomentResidue (M z) (R z) ∂P| ≤ _
  rw [hsplit]
  have hRle : (∫ z, Complex.normSq (R z) ∂P) ≤ unfinishedJumpL2Bound F :=
    integral_normSq_realizedUnfinishedCorrection_pos_le i F ω start hs
  have hRnonneg : 0 ≤ ∫ z, Complex.normSq (R z) ∂P :=
    integral_nonneg (fun z => Complex.normSq_nonneg _)
  calc
    |(∫ z, Complex.normSq (R z) ∂P) + ∫ z, E z ∂P| ≤
        |(∫ z, Complex.normSq (R z) ∂P)| + |∫ z, E z ∂P| := abs_add_le _ _
    _ = (∫ z, Complex.normSq (R z) ∂P) + |∫ z, E z ∂P| := by
      rw [abs_of_nonneg hRnonneg]
    _ ≤ unfinishedJumpL2Bound F +
        (2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂P) *
          Real.sqrt (∫ z, Complex.normSq (R z) ∂P)) := add_le_add hRle hcs'
    _ ≤ unfinishedJumpL2Bound F +
        (2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂P) *
          Real.sqrt (unfinishedJumpL2Bound F)) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRle)
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    _ = unfinishedJumpL2Bound F + 2 * Real.sqrt
        ((∫ z, Complex.normSq (M z) ∂P) * unfinishedJumpL2Bound F) := by
      rw [Real.sqrt_mul (integral_nonneg (fun z => Complex.normSq_nonneg _))]
      ring

/-- The actual fixed-time corrected-coordinate second moment. -/
noncomputable def correctedTerminalSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  ∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start

/-- Occupied physical bracket through `s`, plus the exact rate-two mean of the
remaining current holding interval.  The second term is one half the outgoing
physical density; no residue is included in this budget. -/
noncomputable def physicalCurrentSecondMomentBudget
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  (∫ z, fixedTimePhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    (1 / 2 : ℝ) * ∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
      ∂independentQuenchedLaw ω start

/-- Solving the quadratic moment inequality.  This elementary lemma keeps the
arithmetic separate from the probability space and makes the constants `2`
and `11` explicit. -/
theorem secondMoment_le_two_budget_add_eleven_of_quadratic_residue
    {V O ρ M C : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hid : V = O + ρ) (hρ : |ρ| ≤ C + 2 * Real.sqrt (M * C))
    (hM : M ≤ 2 * V + 2 * C) :
    V ≤ 2 * O + 11 * C := by
  have hVC : 0 ≤ V + C := add_nonneg hV hC
  have h2C : 0 ≤ 2 * C := mul_nonneg (by norm_num) hC
  have hprod : M * C ≤ (2 * V + 2 * C) * C :=
    mul_le_mul_of_nonneg_right hM hC
  have hsqrt : Real.sqrt (M * C) ≤ Real.sqrt ((2 * V + 2 * C) * C) :=
    Real.sqrt_le_sqrt hprod
  have hupper : V ≤ O + C + 2 * Real.sqrt ((V + C) * (2 * C)) := by
    have hrad : (2 * V + 2 * C) * C = (V + C) * (2 * C) := by ring
    rw [← hrad]
    calc
      V = O + ρ := hid
      _ ≤ O + |ρ| := add_le_add_right (le_abs_self ρ) O
      _ ≤ O + (C + 2 * Real.sqrt (M * C)) := add_le_add_right hρ O
      _ ≤ O + (C + 2 * Real.sqrt ((2 * V + 2 * C) * C)) := by
        exact add_le_add_right (add_le_add_right
          (mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 by norm_num)) C) O
      _ = O + C + 2 * Real.sqrt ((2 * V + 2 * C) * C) := by ring
  rw [Real.sqrt_mul hVC] at hupper
  have hVCsq := Real.sq_sqrt hVC
  have h2Csq := Real.sq_sqrt h2C
  have hyoung := sq_nonneg (Real.sqrt (V + C) - 2 * Real.sqrt (2 * C))
  nlinarith

/-- The physical budget controls the terminal second moment with the completely
explicit linear constant `2 * O + 11 * unfinishedJumpL2Bound F`. -/
theorem correctedTerminalSecondMoment_le_two_budget_add_eleven
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    correctedTerminalSecondMoment i F ω start s ≤
      2 * physicalCurrentSecondMomentBudget i F ω start s +
        11 * unfinishedJumpL2Bound F := by
  let P := independentQuenchedLaw ω start
  let V := correctedTerminalSecondMoment i F ω start s
  let O := physicalCurrentSecondMomentBudget i F ω start s
  let M := ∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
    (firstArrivalAfter (s : ℝ)) z) ∂P
  let R := ∫ z, unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z) ∂P
  let C := unfinishedJumpL2Bound F
  have hV : 0 ≤ V := integral_nonneg (fun z => Complex.normSq_nonneg _)
  have hC : 0 ≤ C := unfinishedJumpL2Bound_nonneg F
  have hid : V = O + R := by
    dsimp only [V, O, R, correctedTerminalSecondMoment,
      physicalCurrentSecondMomentBudget]
    exact integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_half_density_add_residue
      i F ω start hs
  have hρ : |R| ≤ C + 2 * Real.sqrt (M * C) := by
    dsimp only [R, M, C]
    exact abs_integral_unfinishedResidue_le i F ω start hs
  have hM : M ≤ 2 * V + 2 * C := by
    dsimp only [M, V, C, correctedTerminalSecondMoment]
    exact integral_normSq_firstArrival_le_two_add_two_unfinishedBound i F ω start hs
  exact secondMoment_le_two_budget_add_eleven_of_quadratic_residue hV hC hid hρ hM

/-- Pointwise occupied-time bound from the literal physical energy cap.  This
is an interval integral of the actual outgoing density, not an arrival-count
surrogate. -/
theorem fixedTimePhysicalBracketOccupation_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    fixedTimePhysicalBracketOccupation i F ω start s z ≤
      2 * completedJumpEnergyCap i F ω start * (s : ℝ) := by
  let c := realizedJumpClock z.1
  let E := completedJumpEnergyCap i F ω start
  have hIi : IntervalIntegrable (fun u => physicalJumpBracketDensity i F ω start
      (c.count u) z) MeasureTheory.volume 0 (s : ℝ) :=
    c.intervalIntegrable_subordinate
      (fun n => physicalJumpBracketDensity i F ω start n z) 0 (s : ℝ)
  have hconst : IntervalIntegrable (fun _ : ℝ => 2 * E) MeasureTheory.volume 0 (s : ℝ) :=
    intervalIntegrable_const
  have hpoint (u : ℝ) (_hu : u ∈ Set.Icc (0 : ℝ) (s : ℝ)) :
      physicalJumpBracketDensity i F ω start (c.count u) z ≤ 2 * E := by
    rw [physicalJumpBracketDensity_eq_two_completed]
    exact mul_le_mul_of_nonneg_left
      (completedJumpBracketDensity_le_energyCap i F ω start _ z) (by norm_num)
  unfold fixedTimePhysicalBracketOccupation
  calc
    (∫ u in (0 : ℝ)..(s : ℝ), physicalJumpBracketDensity i F ω start
        ((realizedJumpClock z.1).count u) z) ≤
        ∫ _u in (0 : ℝ)..(s : ℝ), 2 * E :=
      intervalIntegral.integral_mono_on s.coe_nonneg hIi hconst hpoint
    _ = 2 * E * (s : ℝ) := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring

/-- The physical occupation/current budget has an explicit affine upper bound
in time. -/
theorem physicalCurrentSecondMomentBudget_le_affine
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    physicalCurrentSecondMomentBudget i F ω start s ≤
      2 * completedJumpEnergyCap i F ω start * (s : ℝ) +
        completedJumpEnergyCap i F ω start := by
  let P := independentQuenchedLaw ω start
  let E := completedJumpEnergyCap i F ω start
  have hfix : Integrable (fixedTimePhysicalBracketOccupation i F ω start s) P :=
    integrable_fixedTimePhysicalBracketOccupation i F ω start s
  have hd : Integrable (realizedPhysicalJumpBracketDensity i F ω start s) P := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i F ω start s).aestronglyMeasurable
      (2 * E)
    filter_upwards with z
    exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
  have hocc : (∫ z, fixedTimePhysicalBracketOccupation i F ω start s z ∂P) ≤
      2 * E * (s : ℝ) := by
    calc
      _ ≤ ∫ _z, 2 * E * (s : ℝ) ∂P := integral_mono hfix (integrable_const _)
        (fixedTimePhysicalBracketOccupation_le_two_energyCap_mul i F ω start s)
      _ = 2 * E * (s : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  have hdle : (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) ≤ 2 * E := by
    calc
      _ ≤ ∫ _z, 2 * E ∂P := by
        apply integral_mono hd (integrable_const _)
        intro z
        rw [← Real.norm_of_nonneg (realizedPhysicalJumpBracketDensity_nonneg i F ω start s z)]
        exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
      _ = 2 * E := by rw [integral_const, probReal_univ, one_smul]
  unfold physicalCurrentSecondMomentBudget
  calc
    _ ≤ 2 * E * (s : ℝ) + (1 / 2 : ℝ) * (2 * E) :=
      add_le_add hocc (mul_le_mul_of_nonneg_left hdle (by norm_num))
    _ = 2 * E * (s : ℝ) + E := by ring

/-- The explicit coordinate envelope: four capped energies per unit time, two
for the current endpoint term, and eleven unfinished-correction envelopes. -/
noncomputable def correctedCoordinateSecondMomentEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  4 * completedJumpEnergyCap i F ω start * (s : ℝ) +
    2 * completedJumpEnergyCap i F ω start + 11 * unfinishedJumpL2Bound F

/-- **Unconditional positive-time terminal second-moment envelope.**  No
terminal-moment input is assumed: it is derived from physical occupation and
the proved unfinished-residue bound. -/
theorem correctedTerminalSecondMoment_le_coordinateEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    correctedTerminalSecondMoment i F ω start s ≤
      correctedCoordinateSecondMomentEnvelope i F ω start s := by
  have hmain := correctedTerminalSecondMoment_le_two_budget_add_eleven i F ω start hs
  have hphys := physicalCurrentSecondMomentBudget_le_affine i F ω start s
  unfold correctedCoordinateSecondMomentEnvelope
  dsimp only [correctedTerminalSecondMoment] at hmain ⊢
  linarith

/-- A stopped increment's second moment is bounded by the terminal coordinate
envelope, because the true two-time martingale identity subtracts a nonnegative
initial second moment. -/
theorem integral_normSq_realizedCorrectedIncrement_le_coordinateEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) (ht : 0 < t) :
    (∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start) ≤
      correctedCoordinateSecondMomentEnvelope i F ω start t := by
  have hid := integral_normSq_realizedCorrectedIncrement_eq_moment_sub i F ω start hrt
  have hstart : 0 ≤ ∫ z, Complex.normSq (realizedCorrectedVectorProcess F ω start r z i)
      ∂independentQuenchedLaw ω start := integral_nonneg (fun z => Complex.normSq_nonneg _)
  have hterm := correctedTerminalSecondMoment_le_coordinateEnvelope i F ω start ht
  change (∫ z, Complex.normSq (realizedCorrectedVectorProcess F ω start t z i)
    ∂independentQuenchedLaw ω start) ≤ _ at hterm
  change ∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
    ∂independentQuenchedLaw ω start ≤ _
  rw [hid]
  linarith

/-- Squared Euclidean norm of the corrected vector as the sum of its two
coordinate second squares. -/
lemma norm_sq_realizedCorrectedVectorIncrement_eq_sum
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (r t : ℝ≥0) (z : QuenchedSpace) :
    ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2 =
      ∑ i : Axis, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _hi
  exact (Complex.normSq_eq_norm_sq _).symm

/-- The two-coordinate version of `correctedCoordinateSecondMomentEnvelope`.
No common energy cap or coordinate-independence assertion is introduced. -/
noncomputable def correctedVectorSecondMomentEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (t : ℝ≥0) : ℝ :=
  ∑ i : Axis, correctedCoordinateSecondMomentEnvelope i F ω start t

private lemma integral_normSq_vectorIncrement_eq_sum
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (r t : ℝ≥0) :
    (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
      ∂independentQuenchedLaw ω start) =
    ∑ i : Axis, ∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  have hi (i : Axis) : Integrable (fun z => Complex.normSq
      (realizedCorrectedVectorIncrement F ω start r t z i)) P := by
    have h := (memLp_realizedCorrectedIncrement_two i F ω start r t).integrable_norm_pow
      (by norm_num)
    simpa only [Complex.normSq_eq_norm_sq] using h
  calc
    _ = ∫ z, ∑ i : Axis, Complex.normSq
        (realizedCorrectedVectorIncrement F ω start r t z i) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      exact norm_sq_realizedCorrectedVectorIncrement_eq_sum F ω start r t z
    _ = _ := integral_finsetSum _ (fun i _hi => hi i)

/-- Integrated vector increments have the same explicit terminal envelope,
obtained by summing the two genuinely model-specific coordinate estimates. -/
theorem integral_normSq_realizedCorrectedVectorIncrement_le_vectorEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) (ht : 0 < t) :
    (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
      ∂independentQuenchedLaw ω start) ≤
      correctedVectorSecondMomentEnvelope F ω start t := by
  rw [integral_normSq_vectorIncrement_eq_sum]
  unfold correctedVectorSecondMomentEnvelope
  exact Finset.sum_le_sum (fun i _hi =>
    integral_normSq_realizedCorrectedIncrement_le_coordinateEnvelope i F ω start hrt ht)

/-- **Continuous-time corridor with the terminal moment supplied by the
model.**  This is the previous all-time dyadic Doob estimate, now with an
explicit unconditional terminal numerator instead of a user-supplied `K`. -/
theorem measureReal_correctedIntervalCrossing_le_vectorEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) (ε : ℝ≥0) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real
      (ContinuousTimeMaximal.correctedIntervalCrossing F ω start s t (ε : ℝ)) ≤
      correctedVectorSecondMomentEnvelope F ω start t / (ε : ℝ) := by
  calc
    _ ≤ (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε : ℝ) :=
      ContinuousTimeMaximal.measureReal_correctedIntervalCrossing_le F ω start hst ε hε
    _ ≤ correctedVectorSecondMomentEnvelope F ω start t / (ε : ℝ) :=
      div_le_div_of_nonneg_right
        (integral_normSq_realizedCorrectedVectorIncrement_le_vectorEnvelope F ω start hst ht)
        (by exact_mod_cast hε.le)

/-- Normalized form of the closed continuous-time corridor.  Division by the
positive amplitude is exact; there is no remaining normalized second-moment
premise. -/
theorem measureReal_normalizedCorrectedIntervalCrossing_le_vectorEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0, s ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start s u z‖ ^ 2 / a ^ 2} ≤
      correctedVectorSecondMomentEnvelope F ω start t / (ε * a ^ 2) := by
  calc
    _ ≤ (∫ z, ‖realizedCorrectedVectorIncrement F ω start s t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε * a ^ 2) :=
      ContinuousTimeMaximal.measureReal_normalizedCorrectedIntervalCrossing_le
        F ω start hst ha hε
    _ ≤ correctedVectorSecondMomentEnvelope F ω start t / (ε * a ^ 2) :=
      div_le_div_of_nonneg_right
        (integral_normSq_realizedCorrectedVectorIncrement_le_vectorEnvelope F ω start hst ht)
        (mul_nonneg hε.le (sq_nonneg a))

end

end SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
