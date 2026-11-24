import SquareIce.Probability.PhysicalSecondMomentEnvelope

set_option maxHeartbeats 1000000

/-!
# Normalized physical diagonal brackets

This module connects the exact normalized corrected diagonal covariance to the
integrated physical occupation/current budget.  The unfinished self/cross
residue is retained in the exact identity and then proved negligible under an
inverse-square normalization tending to zero and convergence of the normalized
physical budget.  No off-diagonal cancellation, bracket convergence, `qbrsum`,
tightness, or QIP statement is assumed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.JointHermitianCovariation
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope

/-- If the normalized physical budget converges, the quadratic-residue
estimate makes the normalized unfinished self/cross residue tend to zero.
The proof keeps the completed-arrival moment `M`, rather than pretending it
is the continuous terminal moment `V`. -/
private lemma tendsto_normalizedResidue_of_budget
    (C L : ℝ) (b O V M ρ : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hb0 : ∀ n, 0 ≤ b n)
    (hM0 : ∀ n, 0 ≤ M n)
    (hO : Tendsto (fun n => b n * O n) atTop (𝓝 L))
    (hV : ∀ n, V n ≤ 2 * O n + 11 * C)
    (hM : ∀ n, M n ≤ 2 * V n + 2 * C)
    (hρ : ∀ n, |ρ n| ≤ C + 2 * Real.sqrt (M n * C)) :
    Tendsto (fun n => b n * ρ n) atTop (𝓝 0) := by
  have hbC : Tendsto (fun n => b n * C) atTop (𝓝 0) := by
    simpa using hb.mul_const C
  have hbM_le (n : ℕ) :
      b n * M n ≤ 4 * (b n * O n) + (24 * C) * b n := by
    calc
      b n * M n ≤ b n * (2 * V n + 2 * C) :=
        mul_le_mul_of_nonneg_left (hM n) (hb0 n)
      _ ≤ b n * (2 * (2 * O n + 11 * C) + 2 * C) := by
        apply mul_le_mul_of_nonneg_left _ (hb0 n)
        linarith [hV n]
      _ = 4 * (b n * O n) + (24 * C) * b n := by ring
  have hg : Tendsto (fun n => 4 * (b n * O n) + (24 * C) * b n)
      atTop (𝓝 (4 * L)) := by
    simpa only [mul_zero, add_zero] using
      (hO.const_mul 4).add (hb.const_mul (24 * C))
  have hgbound : ∀ᶠ n in atTop,
      4 * (b n * O n) + (24 * C) * b n ≤ 4 * L + 1 :=
    hg.eventually_le_const (by linarith)
  have hbounded : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ fun n => b n * M n) := by
    apply isBoundedUnder_of_eventually_le (a := 4 * L + 1)
    filter_upwards [hgbound] with n hn
    change ‖b n * M n‖ ≤ 4 * L + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb0 n) (hM0 n))]
    exact (hbM_le n).trans hn
  have hprod : Tendsto (fun n => (b n * M n) * (b n * C)) atTop (𝓝 0) :=
    Filter.isBoundedUnder_le_mul_tendsto_zero hbounded hbC
  have hsqrt : Tendsto (fun n => Real.sqrt ((b n * M n) * (b n * C)))
      atTop (𝓝 0) := by
    simpa using hprod.sqrt
  have hmajor : Tendsto
      (fun n => b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hbC.add (hsqrt.const_mul 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n =>
    b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)))
  · filter_upwards with n
    exact norm_nonneg _
  · filter_upwards with n
    calc
      ‖b n * ρ n‖ = b n * |ρ n| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb0 n)]
      _ ≤ b n * (C + 2 * Real.sqrt (M n * C)) :=
        mul_le_mul_of_nonneg_left (hρ n) (hb0 n)
      _ = b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)) := by
        have hsqrt_point : Real.sqrt ((b n * M n) * (b n * C)) =
            b n * Real.sqrt (M n * C) := by
          rw [show (b n * M n) * (b n * C) = b n ^ 2 * (M n * C) by ring,
            Real.sqrt_mul (sq_nonneg (b n)), Real.sqrt_sq (hb0 n)]
        rw [hsqrt_point]
        ring
  · exact hmajor

/-- Inverse-square normalization of the integrated fixed-time physical
occupation. -/
noncomputable def normalizedFixedTimePhysicalOccupation
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * ∫ z, fixedTimePhysicalBracketOccupation i F ω start s z
    ∂independentQuenchedLaw ω start

/-- Inverse-square normalization of the integrated current outgoing density. -/
noncomputable def normalizedIntegratedPhysicalDensity
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * ∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
    ∂independentQuenchedLaw ω start

/-- Inverse-square normalization of the complete physical occupation/current
second-moment budget. -/
noncomputable def normalizedPhysicalBudget
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * physicalCurrentSecondMomentBudget i F ω start s

/-- Inverse-square normalization of the literal unfinished self/cross residue. -/
noncomputable def normalizedUnfinishedResidue
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * ∫ z, unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z)
    ∂independentQuenchedLaw ω start

/-- Inverse-square normalization of the actual corrected terminal moment. -/
noncomputable def normalizedCorrectedSecondMoment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * correctedTerminalSecondMoment i F ω start s

/-- Normalization commutes with the exact occupation/current budget split. -/
theorem normalizedPhysicalBudget_eq_occupation_add_half_density
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) :
    normalizedPhysicalBudget a i F ω start s =
      normalizedFixedTimePhysicalOccupation a i F ω start s +
        (1 / 2 : ℝ) * normalizedIntegratedPhysicalDensity a i F ω start s := by
  unfold normalizedPhysicalBudget normalizedFixedTimePhysicalOccupation
    normalizedIntegratedPhysicalDensity physicalCurrentSecondMomentBudget
  ring

/-- **Exact normalized diagonal physical identity.**  No part of the
unfinished self/cross residue is discarded. -/
theorem normalizedCorrectedSecondMoment_eq_budget_add_residue
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    normalizedCorrectedSecondMoment a i F ω start s =
      normalizedPhysicalBudget a i F ω start s +
        normalizedUnfinishedResidue a i F ω start s := by
  unfold normalizedCorrectedSecondMoment normalizedPhysicalBudget
    normalizedUnfinishedResidue correctedTerminalSecondMoment
    physicalCurrentSecondMomentBudget
  rw [integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_half_density_add_residue
    i F ω start hs]
  ring

/-- The integrated current endpoint term is negligible under every
inverse-square normalization tending to zero.  The times are unconstrained. -/
theorem tendsto_normalizedIntegratedPhysicalDensity
    (a : ℕ → ℝ) (s : ℕ → ℝ≥0)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) atTop (𝓝 0))
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Tendsto (fun n => normalizedIntegratedPhysicalDensity (a n) i F ω start (s n))
      atTop (𝓝 0) := by
  let P := fun (_n : ℕ) => independentQuenchedLaw ω start
  let D := fun (n : ℕ) => ∫ z, realizedPhysicalJumpBracketDensity i F ω start (s n) z ∂P n
  have hDint (n : ℕ) : Integrable
      (realizedPhysicalJumpBracketDensity i F ω start (s n)) (P n) := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i F ω start (s n)).aestronglyMeasurable
      (2 * completedJumpEnergyCap i F ω start)
    filter_upwards with z
    exact norm_realizedPhysicalJumpBracketDensity_le i F ω start (s n) z
  have hD0 (n : ℕ) : 0 ≤ D n := integral_nonneg fun z =>
    realizedPhysicalJumpBracketDensity_nonneg i F ω start (s n) z
  have hDle (n : ℕ) : D n ≤ 2 * completedJumpEnergyCap i F ω start := by
    calc
      D n ≤ ∫ _z, 2 * completedJumpEnergyCap i F ω start ∂P n := by
        apply integral_mono (hDint n) (integrable_const _)
        intro z
        rw [← Real.norm_of_nonneg
          (realizedPhysicalJumpBracketDensity_nonneg i F ω start (s n) z)]
        exact norm_realizedPhysicalJumpBracketDensity_le i F ω start (s n) z
      _ = 2 * completedJumpEnergyCap i F ω start := by
        rw [integral_const, probReal_univ, one_smul]
  apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (sq_nonneg (a n))) (hD0 n))
    (fun n => mul_le_mul_of_nonneg_left (hDle n) (inv_nonneg.mpr (sq_nonneg (a n))))
  simpa using ha.mul_const (2 * completedJumpEnergyCap i F ω start)

/-- **Physical normalized diagonal limit theorem.**  The only limit input is
convergence of the integrated fixed-time physical occupation.  The current
term and the complete unfinished self/cross residue are proved to vanish. -/
theorem tendsto_normalizedCorrectedSecondMoment_of_occupation
    (a : ℕ → ℝ) (s : ℕ → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) atTop (𝓝 0))
    (hs : ∀ n, 0 < s n)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hocc : Tendsto
      (fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n))
      atTop (𝓝 L)) :
    Tendsto (fun n => normalizedCorrectedSecondMoment (a n) i F ω start (s n))
      atTop (𝓝 L) := by
  have hcurrent := tendsto_normalizedIntegratedPhysicalDensity a s ha i F ω start
  have hO : Tendsto (fun n => normalizedPhysicalBudget (a n) i F ω start (s n))
      atTop (𝓝 L) := by
    have heq : (fun n => normalizedPhysicalBudget (a n) i F ω start (s n)) =
        fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n) +
          (1 / 2 : ℝ) * normalizedIntegratedPhysicalDensity (a n) i F ω start (s n) := by
      funext n
      exact normalizedPhysicalBudget_eq_occupation_add_half_density
        (a n) i F ω start (s n)
    rw [heq]
    simpa using hocc.add (hcurrent.const_mul (1 / 2 : ℝ))
  have hρ : Tendsto (fun n => normalizedUnfinishedResidue (a n) i F ω start (s n))
      atTop (𝓝 0) := by
    apply tendsto_normalizedResidue_of_budget
      (C := unfinishedJumpL2Bound F) (L := L)
      (b := fun n => (a n ^ 2)⁻¹)
      (O := fun n => physicalCurrentSecondMomentBudget i F ω start (s n))
      (V := fun n => correctedTerminalSecondMoment i F ω start (s n))
      (M := fun n => ∫ z, Complex.normSq
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        ∂independentQuenchedLaw ω start)
      (ρ := fun n => ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start (s n) z)
        ∂independentQuenchedLaw ω start)
    · exact ha
    · exact fun n => inv_nonneg.mpr (sq_nonneg (a n))
    · exact fun n => integral_nonneg fun z => Complex.normSq_nonneg _
    · exact hO
    · exact fun n => correctedTerminalSecondMoment_le_two_budget_add_eleven
        i F ω start (hs n)
    · exact fun n => integral_normSq_firstArrival_le_two_add_two_unfinishedBound
        i F ω start (hs n)
    · exact fun n => abs_integral_unfinishedResidue_le i F ω start (hs n)
  have hlim := hO.add hρ
  have heq : (fun n => normalizedPhysicalBudget (a n) i F ω start (s n) +
      normalizedUnfinishedResidue (a n) i F ω start (s n)) =
      (fun n => normalizedCorrectedSecondMoment (a n) i F ω start (s n)) := by
    funext n
    exact (normalizedCorrectedSecondMoment_eq_budget_add_residue
      (a n) i F ω start (hs n)).symm
  rw [heq] at hlim
  simpa using hlim

/-- On the diagonal, the normalized Hermitian mesh-covariance entry is the
real corrected increment second moment with inverse-square weight. -/
theorem normalizedDiagonalIncrementCovariance_eq_ofReal_integral_normSq
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (r t : ℝ≥0) :
    normalizedRealizedCorrectedIncrementCovariance a i i F ω start r t =
      (((a ^ 2)⁻¹ * ∫ z, Complex.normSq
        (realizedCorrectedVectorIncrement F ω start r t z i)
        ∂independentQuenchedLaw ω start : ℝ) : ℂ) := by
  unfold normalizedRealizedCorrectedIncrementCovariance
    realizedCorrectedIncrementCovariance
  simp_rw [Complex.mul_conj]
  norm_cast
  rw [← inv_pow]

/-- **Same-block normalized diagonal physical decomposition.**  The occupied
physical brackets, outgoing current densities and unfinished self/cross
residues at both endpoints remain explicit.  This identity concerns arbitrary
`i = j`; it neither asserts nor assumes that an off-diagonal entry vanishes. -/
theorem normalizedDiagonalIncrementCovariance_eq_physical_residue_sub
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    normalizedRealizedCorrectedIncrementCovariance a i i F ω start r t =
      (((normalizedPhysicalBudget a i F ω start t +
          normalizedUnfinishedResidue a i F ω start t) -
        (normalizedPhysicalBudget a i F ω start r +
          normalizedUnfinishedResidue a i F ω start r) : ℝ) : ℂ) := by
  let P := independentQuenchedLaw ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hbase := integral_normSq_inv_smul_realizedCorrectedIncrement_eq_normalized_occupation_density_residue_sub
    i F ω start hr hrt a
  have hscale : (∫ z, Complex.normSq ((a : ℂ)⁻¹ * D r t z i) ∂P) =
      (a ^ 2)⁻¹ * ∫ z, Complex.normSq (D r t z i) ∂P := by
    calc
      _ = ∫ z, (a ^ 2)⁻¹ * Complex.normSq (D r t z i) ∂P := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal]
        rw [← inv_pow]
        ring
      _ = _ := integral_const_mul _ _
  rw [normalizedDiagonalIncrementCovariance_eq_ofReal_integral_normSq]
  norm_cast
  unfold normalizedPhysicalBudget normalizedUnfinishedResidue
    physicalCurrentSecondMomentBudget
  change (a ^ 2)⁻¹ * ∫ z, Complex.normSq (D r t z i) ∂P = _
  rw [← hscale, hbase]
  ring

/-- At zero left endpoint, the Hermitian diagonal covariance entry is exactly
the real normalized terminal corrected second moment. -/
theorem normalizedDiagonalIncrementCovariance_zero_left
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    normalizedRealizedCorrectedIncrementCovariance a i i F ω start 0 t =
      (normalizedCorrectedSecondMoment a i F ω start t : ℂ) := by
  rw [normalizedDiagonalIncrementCovariance_eq_ofReal_integral_normSq]
  unfold normalizedCorrectedSecondMoment correctedTerminalSecondMoment
  simp_rw [realizedCorrectedIncrement_zero_left_apply]
  rfl

/-- Complex diagonal form of the physical occupation-to-bracket limit. -/
theorem tendsto_normalizedDiagonalIncrementCovariance_zero_left_of_occupation
    (a : ℕ → ℝ) (s : ℕ → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) atTop (𝓝 0))
    (hs : ∀ n, 0 < s n)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hocc : Tendsto
      (fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n))
      atTop (𝓝 L)) :
    Tendsto (fun n => normalizedRealizedCorrectedIncrementCovariance
      (a n) i i F ω start 0 (s n)) atTop (𝓝 (L : ℂ)) := by
  have hreal := tendsto_normalizedCorrectedSecondMoment_of_occupation
    a s L ha hs i F ω start hocc
  have heq : (fun n => normalizedRealizedCorrectedIncrementCovariance
      (a n) i i F ω start 0 (s n)) =
      (fun n => (normalizedCorrectedSecondMoment (a n) i F ω start (s n) : ℂ)) := by
    funext n
    exact normalizedDiagonalIncrementCovariance_zero_left (a n) i F ω start (s n)
  rw [heq]
  exact tendsto_ofReal_iff.mpr hreal

/-- **Normalized physical diagonal bracket on a finite mesh.**  Every block
keeps its occupation/current budget and unfinished self/cross residue.  The
left side is the existing normalized Hermitian mesh covariance, specialized to
one diagonal entry only. -/
theorem normalizedDiagonalIncrementCovariance_mesh_eq_physical_residue
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℕ → ℝ≥0) (hq : ∀ k, q k ≤ q (k + 1))
    (hq0 : 0 < q 0) (n : ℕ) :
    normalizedRealizedCorrectedIncrementCovariance a i i F ω start (q 0) (q n) =
      ∑ k : Fin n,
        (((normalizedPhysicalBudget a i F ω start (q (k + 1)) +
            normalizedUnfinishedResidue a i F ω start (q (k + 1))) -
          (normalizedPhysicalBudget a i F ω start (q k) +
            normalizedUnfinishedResidue a i F ω start (q k)) : ℝ) : ℂ) := by
  rw [normalizedRealizedCorrectedIncrementCovariance_mesh
    a i i F ω start q hq n]
  apply Finset.sum_congr rfl
  intro k _hk
  exact normalizedDiagonalIncrementCovariance_eq_physical_residue_sub
    a i F ω start (hq0.trans_le (monotone_nat_of_le_succ hq (Nat.zero_le k))) (hq k)

end

end SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
