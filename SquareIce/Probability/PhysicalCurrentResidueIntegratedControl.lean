/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalOccupationConditionalDefect
import SquareIce.Probability.PhysicalSecondMomentEnvelope

set_option maxHeartbeats 1200000

/-!
# Integrated absolute control of the current/residue correction

The completed-arrival conditional defect contains the positive remaining
current occupation and the literal unfinished self/cross residue. This file
bounds the *integral of the absolute value* of their sum. This is stronger
than bounding the absolute value of the integral of the signed residue:
pathwise cancellation is not used to erase either term.

The remaining-current term is kept as its exact integrated outgoing physical
density. The self term uses the proved unfinished `L²` envelope and the cross
term retains the actual first-arrival second moment. Arbitrary real and
inverse-square normalizations multiply the complete bound by the corresponding
absolute normalizer. No conditional negligibility, product compensator,
normalized bracket convergence, or QIP conclusion is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControl

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.InfiniteVolume.StationaryCellTrial

/-- The integrated absolute value of the unfinished self/cross residue is
controlled by the two genuine `L²` moments. Unlike an estimate for
`|∫ residue|`, this bound also controls the integral over sets on which the
cross term has either sign. -/
theorem integral_abs_unfinishedSecondMomentResidue_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M R : Ω → ℂ}
    (hM : MemLp M 2 μ) (hR : MemLp R 2 μ) :
    (∫ z, |unfinishedSecondMomentResidue (M z) (R z)| ∂μ) ≤
      (∫ z, Complex.normSq (R z) ∂μ) +
        2 * Real.sqrt ((∫ z, Complex.normSq (M z) ∂μ) *
          (∫ z, Complex.normSq (R z) ∂μ)) := by
  let E : Ω → ℝ := fun z => 2 * (M z * conj (R z)).re
  have hMi : Integrable (fun z => Complex.normSq (M z)) μ := by
    simpa only [Complex.normSq_eq_norm_sq] using hM.integrable_norm_pow (by norm_num)
  have hRi : Integrable (fun z => Complex.normSq (R z)) μ := by
    simpa only [Complex.normSq_eq_norm_sq] using hR.integrable_norm_pow (by norm_num)
  have hRstar : MemLp (fun z => conj (R z)) 2 μ := by
    change MemLp (star R) 2 μ
    exact hR.star
  have hprod : Integrable (fun z => M z * conj (R z)) μ := hM.integrable_mul hRstar
  have hE : Integrable E μ := hprod.re.const_mul 2
  have hres : Integrable (fun z => unfinishedSecondMomentResidue (M z) (R z)) μ := by
    change Integrable (fun z => Complex.normSq (R z) + E z) μ
    exact hRi.add hE
  have hA0 : 0 ≤ᵐ[μ] (fun z => 4 * Complex.normSq (M z)) :=
    ae_of_all _ (fun z => mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have hB0 : 0 ≤ᵐ[μ] (fun z => Complex.normSq (R z)) :=
    ae_of_all _ (fun z => Complex.normSq_nonneg _)
  have hpoint : ∀ᵐ z ∂μ, |E z| ≤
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
  have hcs0 := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := μ) (e := fun z => |E z|) (A := fun z => 4 * Complex.normSq (M z))
    (B := fun z => Complex.normSq (R z)) (hMi.const_mul 4) hRi hA0 hB0 (by
      filter_upwards [hpoint] with z hz
      simpa only [abs_abs] using hz)
  have hcs : (∫ z, |E z| ∂μ) ≤
      2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂μ) *
        Real.sqrt (∫ z, Complex.normSq (R z) ∂μ) := by
    rw [abs_of_nonneg (integral_nonneg (fun z => abs_nonneg (E z)))] at hcs0
    have hAInt : (∫ z, 4 * Complex.normSq (M z) ∂μ) =
        4 * ∫ z, Complex.normSq (M z) ∂μ := integral_const_mul _ _
    rw [hAInt] at hcs0
    rw [show Real.sqrt (4 * ∫ z, Complex.normSq (M z) ∂μ) =
      2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂μ) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num] at hcs0
    exact hcs0
  calc
    (∫ z, |unfinishedSecondMomentResidue (M z) (R z)| ∂μ) ≤
        ∫ z, (Complex.normSq (R z) + |E z|) ∂μ := by
      apply integral_mono_ae hres.abs (hRi.add hE.abs)
      filter_upwards with z
      change |Complex.normSq (R z) + E z| ≤ Complex.normSq (R z) + |E z|
      calc
        |Complex.normSq (R z) + E z| ≤ |Complex.normSq (R z)| + |E z| := abs_add_le _ _
        _ = Complex.normSq (R z) + |E z| := by rw [abs_of_nonneg (Complex.normSq_nonneg _)]
    _ = (∫ z, Complex.normSq (R z) ∂μ) + ∫ z, |E z| ∂μ := integral_add hRi hE.abs
    _ ≤ (∫ z, Complex.normSq (R z) ∂μ) +
        (2 * Real.sqrt (∫ z, Complex.normSq (M z) ∂μ) *
          Real.sqrt (∫ z, Complex.normSq (R z) ∂μ)) := add_le_add_right hcs _
    _ = _ := by rw [Real.sqrt_mul (integral_nonneg (fun z => Complex.normSq_nonneg _))]; ring

/-- Positive-time specialization with the uniform unfinished-correction
second-moment envelope. The first-arrival second moment is deliberately not
replaced by an assumed bound. -/
theorem integral_abs_unfinishedResidue_le_envelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, |unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z)|
      ∂independentQuenchedLaw ω start) ≤
      unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) *
          unfinishedJumpL2Bound F) := by
  let P := independentQuenchedLaw ω start
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := realizedUnfinishedCorrection i F ω start s
  have hM : MemLp M 2 P := memLp_completedJumpRawProcess_firstArrivalAfter_two_independent
    i F ω start s
  have hR : MemLp R 2 P := memLp_realizedUnfinishedCorrection_two i F ω start s
  have hmain := integral_abs_unfinishedSecondMomentResidue_le hM hR
  have hRle : (∫ z, Complex.normSq (R z) ∂P) ≤ unfinishedJumpL2Bound F :=
    integral_normSq_realizedUnfinishedCorrection_pos_le i F ω start hs
  change (∫ z, |unfinishedSecondMomentResidue (M z) (R z)| ∂P) ≤ _ at hmain ⊢
  calc
    _ ≤ (∫ z, Complex.normSq (R z) ∂P) +
        2 * Real.sqrt ((∫ z, Complex.normSq (M z) ∂P) *
          (∫ z, Complex.normSq (R z) ∂P)) := hmain
    _ ≤ unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq (M z) ∂P) * unfinishedJumpL2Bound F) := by
      apply add_le_add hRle
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hRle (integral_nonneg (fun z => Complex.normSq_nonneg _))

/-- Integrated absolute control of the complete current-plus-residue
correction. The nonnegative remaining-current occupation is added, not
cancelled against the signed cross residue; its exact predictable mean is one
half of the integrated outgoing physical density. -/
theorem integral_abs_physicalCurrentResidueCorrection_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, |physicalCurrentResidueCorrection i F ω start s z|
      ∂independentQuenchedLaw ω start) ≤
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
        ∂independentQuenchedLaw ω start) +
      unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) *
          unfinishedJumpL2Bound F) := by
  let P := independentQuenchedLaw ω start
  let U := currentJumpPhysicalBracketOccupation i F ω start s
  let R := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z)
  have hU : Integrable U P := integrable_currentJumpPhysicalBracketOccupation i F ω start s
  have hR : Integrable R P := integrable_unfinishedSecondMomentResidue_firstArrivalAfter
    i F ω start s
  have habs : (∫ z, |physicalCurrentResidueCorrection i F ω start s z| ∂P) ≤
      (∫ z, U z ∂P) + ∫ z, |R z| ∂P := by
    change (∫ z, |U z + R z| ∂P) ≤ (∫ z, U z ∂P) + ∫ z, |R z| ∂P
    calc
      (∫ z, |U z + R z| ∂P) ≤ ∫ z, (|U z| + |R z|) ∂P := by
        apply integral_mono_ae (hU.add hR).abs (hU.abs.add hR.abs)
        filter_upwards with z
        exact abs_add_le _ _
      _ = (∫ z, |U z| ∂P) + ∫ z, |R z| ∂P := integral_add hU.abs hR.abs
      _ = (∫ z, U z ∂P) + ∫ z, |R z| ∂P := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        exact abs_of_nonneg (currentJumpPhysicalBracketOccupation_nonneg i F ω start s z)
  have hRle := integral_abs_unfinishedResidue_le_envelope i F ω start hs
  have hUint : (∫ z, U z ∂P) =
      (1 / 2 : ℝ) * ∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P := by
    dsimp only [U]
    rw [integral_currentJumpPhysicalBracketOccupation_eq_predictable i F ω start hs,
      integral_predictableCurrentJumpPhysicalBracketOccupation_eq_half_density]
  change (∫ z, |physicalCurrentResidueCorrection i F ω start s z| ∂P) ≤ _
  rw [← hUint]
  have hadd : (∫ z, U z ∂P) + (∫ z, |R z| ∂P) ≤
      (∫ z, U z ∂P) + (unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂P) * unfinishedJumpL2Bound F)) :=
    add_le_add_right hRle _
  exact habs.trans (by linarith [hadd])

/-- Arbitrary real normalization scales the complete integrated absolute
bound by `|c|`; the positive current term and both residue terms remain visible
on the right. -/
theorem integral_abs_const_mul_physicalCurrentResidueCorrection_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (c : ℝ) :
    (∫ z, |c * physicalCurrentResidueCorrection i F ω start s z|
      ∂independentQuenchedLaw ω start) ≤
      |c| * ((1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
        ∂independentQuenchedLaw ω start) +
      unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) *
          unfinishedJumpL2Bound F)) := by
  let P := independentQuenchedLaw ω start
  have hmain := integral_abs_physicalCurrentResidueCorrection_le i F ω start hs
  calc
    _ = |c| * ∫ z, |physicalCurrentResidueCorrection i F ω start s z| ∂P := by
      simp_rw [abs_mul]
      exact integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (abs_nonneg c)

/-- Inverse-square physical normalization, written in the same form used by
the normalized diagonal bracket estimates. -/
theorem integral_abs_inverseSquare_normalizedPhysicalCurrentResidueCorrection_le
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, |(a ^ 2)⁻¹ * physicalCurrentResidueCorrection i F ω start s z|
      ∂independentQuenchedLaw ω start) ≤
      (a ^ 2)⁻¹ * ((1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
        ∂independentQuenchedLaw ω start) +
      unfinishedJumpL2Bound F +
        2 * Real.sqrt ((∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) *
          unfinishedJumpL2Bound F)) := by
  have h := integral_abs_const_mul_physicalCurrentResidueCorrection_le
    i F ω start hs ((a ^ 2)⁻¹)
  rwa [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))] at h

/-- A fully explicit envelope. The current density contributes at most the
energy cap, while the actual first-arrival moment is controlled through the
proved terminal corrected second moment, with the unfinished self/cross terms
still present in the square root. -/
theorem integral_abs_inverseSquare_normalizedPhysicalCurrentResidueCorrection_le_envelope
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, |(a ^ 2)⁻¹ * physicalCurrentResidueCorrection i F ω start s z|
      ∂independentQuenchedLaw ω start) ≤
      (a ^ 2)⁻¹ * (completedJumpEnergyCap i F ω start + unfinishedJumpL2Bound F +
        2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope i F ω start s +
          2 * unfinishedJumpL2Bound F) * unfinishedJumpL2Bound F)) := by
  let P := independentQuenchedLaw ω start
  let C := unfinishedJumpL2Bound F
  let E := completedJumpEnergyCap i F ω start
  let M := ∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
    (firstArrivalAfter (s : ℝ)) z) ∂P
  let V := correctedTerminalSecondMoment i F ω start s
  have hbase := integral_abs_inverseSquare_normalizedPhysicalCurrentResidueCorrection_le
    a i F ω start hs
  change (∫ z, |(a ^ 2)⁻¹ * physicalCurrentResidueCorrection i F ω start s z| ∂P) ≤
    (a ^ 2)⁻¹ * ((1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) +
      C + 2 * Real.sqrt (M * C)) at hbase
  have hC : 0 ≤ C := unfinishedJumpL2Bound_nonneg F
  have hMV : M ≤ 2 * V + 2 * C := by
    dsimp only [M, V, C, correctedTerminalSecondMoment]
    exact integral_normSq_firstArrival_le_two_add_two_unfinishedBound i F ω start hs
  have hV : V ≤ correctedCoordinateSecondMomentEnvelope i F ω start s := by
    dsimp only [V]
    exact correctedTerminalSecondMoment_le_coordinateEnvelope i F ω start hs
  have hMle : M ≤ 2 * correctedCoordinateSecondMomentEnvelope i F ω start s + 2 * C := by
    calc
      M ≤ 2 * V + 2 * C := hMV
      _ ≤ _ := by linarith [hV]
  have hdint : Integrable (realizedPhysicalJumpBracketDensity i F ω start s) P := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i F ω start s).aestronglyMeasurable (2 * E)
    filter_upwards with z
    exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
  have hdle : (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) ≤ 2 * E := by
    calc
      _ ≤ ∫ _z, 2 * E ∂P := by
        apply integral_mono hdint (integrable_const _)
        intro z
        rw [← Real.norm_of_nonneg (realizedPhysicalJumpBracketDensity_nonneg i F ω start s z)]
        exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
      _ = 2 * E := by rw [integral_const, probReal_univ, one_smul]
  have hbracket : (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) +
      C + 2 * Real.sqrt (M * C) ≤ E + C +
        2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope i F ω start s + 2 * C) * C) := by
    have hcur : (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) ≤ E := by
      calc
        _ ≤ (1 / 2 : ℝ) * (2 * E) := mul_le_mul_of_nonneg_left hdle (by norm_num)
        _ = E := by ring
    have hcross : 2 * Real.sqrt (M * C) ≤
        2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope i F ω start s + 2 * C) * C) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hMle hC)
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left hbracket (inv_nonneg.mpr (sq_nonneg a)))

end

end SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControl
