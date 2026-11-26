/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

All constructions and proofs in this file are native to the pinned SquareIce
source revision. No external compiled artifacts are used.
-/
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingale

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Normalized natural-grid covariation is conditional physical occupation

Wave 94 proved that the joint-natural projection of the full current and
unfinished self/cross residue vanishes at every deterministic time.  The tower
property propagates that cancellation to every earlier joint-natural past.
Consequently the actual diagonal Doob grid covariation has a normalized
recurrence and whole-grid formula involving only conditional increments of the
literal physical occupation.

The result is a finite-grid identity, not a raw occupation-increment identity:
coarse-grid sampled predictability is neither assumed nor proved.  No common
continuous-time representative, mesh limit, normalized bracket convergence,
tightness or FCLT is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridPredictableOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

/-- The complete current/unfinished correction has zero conditional mean on
every joint-natural past earlier than its deterministic evaluation time.  This
is the tower-property extension of the fixed-time signed-kernel cancellation. -/
theorem condExp_physicalCurrentResidueCorrection_eq_zero_of_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[physicalCurrentResidueCorrection i F ω start t | N s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have htower : P[P[C t | N t] | N s] =ᵐ[P] P[C t | N s] :=
    condExp_condExp_of_le (N.mono hst) (N.le t)
  have hzero : P[P[C t | N t] | N s] =ᵐ[P] 0 := by
    have ht := jointNaturalCurrentResidueProjection_eq_zero i F ω start t
    change P[C t | N t] =ᵐ[P] 0 at ht
    have h := condExp_congr_ae (m := N s) ht
    simpa using h
  exact htower.symm.trans hzero

/-- **Normalized diagonal natural-grid recurrence after the native residue
cancellation.**  Each block is exactly the conditional increment of literal
physical occupation on the preceding joint-natural past.  No current or
unfinished self/cross residue is discarded pathwise: its conditional mean is
zero by `condExp_physicalCurrentResidueCorrection_eq_zero_of_le`. -/
theorem normalizedContinuousWindowGridCovariation_add_one_eq_condExp_physicalOccupation_sub
    (a : ℝ) {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i i F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      normalizedContinuousWindowGridCovariation a i i F ω start s δ n z +
        (a ^ 2)⁻¹ • Complex.ofReal ((independentQuenchedLaw ω start)[fun w =>
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ (n + 1)) w -
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ n) w |
            jointCorrectedNaturalFiltration F ω start
              (correctedGridTime s δ n)] z) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let q := correctedGridTime s δ
  let O := fixedTimePhysicalBracketOccupation i F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hst : q n ≤ q (n + 1) := monotone_correctedGridTime s δ (Nat.le_succ n)
  have hold := normalizedContinuousWindowGridCovariation_add_one_eq_physicalOccupation_currentResidue
    a R hnull s δ n
  have hCt : P[C (q (n + 1)) | N (q n)] =ᵐ[P] 0 :=
    condExp_physicalCurrentResidueCorrection_eq_zero_of_le i F ω start hst
  have hCs : P[C (q n) | N (q n)] =ᵐ[P] 0 :=
    condExp_physicalCurrentResidueCorrection_eq_zero_of_le i F ω start (le_refl (q n))
  have hOadapt : StronglyMeasurable[N (q n)] (O (q n)) :=
    (stronglyAdapted_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull (q n)).mono
      (correctedPastSigma_le_jointCorrectedPastSigma i F ω start (q n))
  have hOself : P[O (q n) | N (q n)] = O (q n) :=
    condExp_of_stronglyMeasurable (N.le (q n)) hOadapt
      (integrable_fixedTimePhysicalBracketOccupation i F ω start (q n))
  have hOdiff : P[fun w => O (q (n + 1)) w - O (q n) w | N (q n)] =ᵐ[P]
      fun z => P[O (q (n + 1)) | N (q n)] z - O (q n) z := by
    have hsub := condExp_sub
      (integrable_fixedTimePhysicalBracketOccupation i F ω start (q (n + 1)))
      (integrable_fixedTimePhysicalBracketOccupation i F ω start (q n)) (N (q n))
    rw [hOself] at hsub
    exact hsub
  filter_upwards [hold, hCt, hCs, hOdiff] with z hz hctz hcsz hodiffz
  change normalizedContinuousWindowGridCovariation a i i F ω start s δ (n + 1) z =
    normalizedContinuousWindowGridCovariation a i i F ω start s δ n z +
      (a ^ 2)⁻¹ • Complex.ofReal (P[fun w => O (q (n + 1)) w - O (q n) w | N (q n)] z)
  rw [hz, hodiffz, hctz, hcsz]
  simp only [Pi.zero_apply, sub_zero, add_zero]
  rfl

/-- **Whole-grid conditional-occupation formula.**  The normalized actual Doob
covariation at index `n` is AE equal to the sum of the conditional physical
occupation increments over precisely the first `n` blocks.  It is not replaced
by the unconditioned random increment `O (s+nδ) - O s`. -/
theorem normalizedContinuousWindowGridCovariation_eq_sum_condExp_physicalOccupation_sub
    (a : ℝ) {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i i F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (a ^ 2)⁻¹ • Complex.ofReal ((independentQuenchedLaw ω start)[fun w =>
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ (k + 1)) w -
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ k) w |
            jointCorrectedNaturalFiltration F ω start
              (correctedGridTime s δ k)] z) := by
  induction n with
  | zero =>
      filter_upwards with z
      simp only [normalizedContinuousWindowGridCovariation_zero, Finset.sum_range_zero]
  | succ n ih =>
      filter_upwards [ih,
        normalizedContinuousWindowGridCovariation_add_one_eq_condExp_physicalOccupation_sub
          a R hnull s δ n] with z hzn hstep
      rw [hstep, hzn, Finset.sum_range_succ]

/-- On the first block based at time zero, the conditional occupation
increment is deterministic.  Thus the actual normalized one-step Doob
covariation is AE the inverse-square normalization of mean physical occupation
at the endpoint; the initial occupation vanishes exactly. -/
theorem normalizedContinuousWindowGridCovariation_one_zero_left_eq_ofReal_integral_occupation
    (a : ℝ) {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (δ : ℝ≥0) :
    normalizedContinuousWindowGridCovariation a i i F ω start 0 δ 1 =ᵐ[
      independentQuenchedLaw ω start] fun _z =>
        (a ^ 2)⁻¹ • Complex.ofReal (∫ w,
          fixedTimePhysicalBracketOccupation i F ω start δ w
            ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start
  have h := normalizedContinuousWindowGridCovariation_add_one_eq_condExp_physicalOccupation_sub
    a R hnull 0 δ 0
  norm_num [correctedGridTime] at h
  rw [jointCorrectedNaturalFiltration_zero, condExp_bot] at h
  filter_upwards [h] with z hz
  change normalizedContinuousWindowGridCovariation a i i F ω start 0 δ 1 z =
    (a ^ 2)⁻¹ • Complex.ofReal (∫ w, O δ w ∂P)
  rw [hz]
  simp only [RCLike.real_smul_eq_coe_mul]
  simp [O, P]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridPredictableOccupation
