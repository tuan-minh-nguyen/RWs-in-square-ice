/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.DiagonalArrowDeterministicCovariation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Exact normalized natural-grid brackets on the diagonal-arrow model

The deterministic linear covariation constructed for the nonconstant local-arrow
observable is used to evaluate every conditional physical-occupation block in
the actual continuous-time Doob grid.  This avoids the prefix-reconstruction
route, which is false on this model.  No mesh limit is needed after diffusive
normalization and acceleration: the terminal diagonal bracket is exact on every
finite grid, and the off-diagonal bracket is exactly zero.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.DiagonalArrowNormalizedGrid

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariation

/-- On the diagonal-arrow model, the literal continuous-natural-time Doob
covariation based at `s` is exactly the increment of the deterministic linear
covariation between the grid endpoints.  The statement is for every grid index
and both coordinate pairs, with no reconstructed-prefix or null-visibility
assumption. -/
theorem continuousWindowGridCovariation_diagonalEnvironment
    (i j : Axis) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s δ n =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun _z =>
        diagonalArrowLinearCovariation i j start (correctedGridTime s δ n) -
          diagonalArrowLinearCovariation i j start s := by
  let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
  let N := jointCorrectedNaturalFiltration diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start
  let q := correctedGridTime s δ
  let O := fixedTimeHermitianOccupation i j diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start
  let L := diagonalArrowLinearCovariation i j start
  induction n with
  | zero =>
      filter_upwards with z
      simp [continuousWindowGridCovariation_zero, correctedGridTime]
  | succ n ih =>
      have hstep := continuousWindowGridCovariation_add_one_eq_condExp_occupation_of_all_count
        i j diagonalArrowObservable exitVisibilityDiagonalEnvironment start s δ n
      have hdiff : (fun w => O (q (n + 1)) w - O (q n) w) =ᵐ[P]
          fun _w => L (q (n + 1)) - L (q n) := by
        filter_upwards [ae_allTime_fixedTimeHermitianOccupation_diagonalEnvironment
          i j start] with w hw
        dsimp only [O, L]
        rw [hw, hw]
      have hcond : P[fun w => O (q (n + 1)) w - O (q n) w | N (q n)] =ᵐ[P]
          fun _w => L (q (n + 1)) - L (q n) := by
        have h := condExp_congr_ae (m := N (q n)) hdiff
        rw [condExp_const (N.le (q n))] at h
        exact h
      change continuousWindowGridCovariation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s δ (n + 1) =ᵐ[P]
        fun _z => L (q (n + 1)) - L s
      change continuousWindowGridCovariation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s δ n =ᵐ[P]
        fun _z => L (q n) - L s at ih
      change continuousWindowGridCovariation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s δ (n + 1) =ᵐ[P]
        fun z => continuousWindowGridCovariation i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start s δ n z +
            P[fun w => O (q (n + 1)) w - O (q n) w | N (q n)] z at hstep
      filter_upwards [ih, hstep, hcond] with z hiz hstepz hcondz
      rw [hstepz, hiz, hcondz]
      ring

/-- Inverse-square normalization of the actual Doob grid bracket. -/
theorem normalizedContinuousWindowGridCovariation_diagonalEnvironment
    (a : ℝ) (i j : Axis) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s δ n =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun _z => (a ^ 2)⁻¹ •
        (diagonalArrowLinearCovariation i j start (correctedGridTime s δ n) -
          diagonalArrowLinearCovariation i j start s) := by
  filter_upwards [continuousWindowGridCovariation_diagonalEnvironment
    i j start s δ n] with z hz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i j diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start s δ n z = _
  rw [hz]

/-- One common full-measure event identifies every coordinate pair and every
index of the normalized finite-grid bracket. -/
theorem ae_all_normalizedContinuousWindowGridCovariation_diagonalEnvironment
    (a : ℝ) (start : Lattice) (s δ : ℝ≥0) :
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      ∀ (i j : Axis) (n : ℕ),
        normalizedContinuousWindowGridCovariation a i j diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start s δ n z =
          (a ^ 2)⁻¹ •
            (diagonalArrowLinearCovariation i j start (correctedGridTime s δ n) -
              diagonalArrowLinearCovariation i j start s) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro n
  exact normalizedContinuousWindowGridCovariation_diagonalEnvironment
    a i j start s δ n

/-- **Exact terminal diagonal bracket on every finite accelerated mesh.**
If `n * δ = s`, then accelerating time by `T` and dividing space by `sqrt T`
makes the actual normalized Doob-grid bracket at the terminal index exactly
`s`, for every nonzero `T`. -/
theorem normalizedContinuousWindowGridCovariation_diagonal_terminal
    {T : ℝ≥0} (hT : T ≠ 0) (i : Axis) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) (hn : (n : ℝ≥0) * δ = s) :
    normalizedContinuousWindowGridCovariation (Real.sqrt (T : ℝ)) i i
        diagonalArrowObservable exitVisibilityDiagonalEnvironment start
        0 (T * δ) n =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun (_z : QuenchedSpace) => (s : ℂ) := by
  have hq : correctedGridTime 0 (T * δ) n = T * s := by
    unfold correctedGridTime
    simp only [zero_add]
    calc
      (n : ℝ≥0) * (T * δ) = T * ((n : ℝ≥0) * δ) := by ac_rfl
      _ = T * s := by rw [hn]
  filter_upwards [normalizedContinuousWindowGridCovariation_diagonalEnvironment
    (Real.sqrt (T : ℝ)) i i start 0 (T * δ) n] with z hz
  rw [hz, hq, diagonalArrowLinearCovariation_zero i i start z]
  simp only [sub_zero]
  exact normalized_diagonalArrowLinearCovariation_self hT i start s

/-- The normalized off-diagonal terminal bracket is exactly zero on every
finite accelerated mesh, without excluding the zero scale. -/
theorem normalizedContinuousWindowGridCovariation_offDiagonal_terminal
    (T : ℝ≥0) (start : Lattice) (δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation (Real.sqrt (T : ℝ)) 0 1
        diagonalArrowObservable exitVisibilityDiagonalEnvironment start
        0 (T * δ) n =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 := by
  filter_upwards [normalizedContinuousWindowGridCovariation_diagonalEnvironment
    (Real.sqrt (T : ℝ)) 0 1 start 0 (T * δ) n] with z hz
  rw [hz, diagonalArrowLinearCovariation_offDiagonal,
    diagonalArrowLinearCovariation_offDiagonal]
  simp

end

end SquareIce.FullPlaneWalk.DiagonalArrowNormalizedGrid
