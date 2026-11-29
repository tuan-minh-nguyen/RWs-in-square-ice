/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardBackwardCurrent
import Mathlib.Probability.ProbabilityMassFunction.Integrals

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The adjoint outgoing kernel and finite backward current reversal

This module constructs the outgoing-choice law whose rates are exactly the
`qfb` adjoint rates. At total jump rate two, its signed-current mean is half
the backward compensator and its uncentered current second moment is half the
backward bracket density.

A composed choice reversal flips every direction and reverses the order of the
choices. On the literal length-`N` prefix it sends the forward walk from its
terminal point back along the original trajectory. This is a finite-prefix
construction; no all-time prefix reconstruction or stationary reversed law is
asserted here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The four outgoing rates of the adjoint environment walk on the original
augmented environment/offset state. -/
def qfbAdjointRate (U : Rect) (a : Environment × GridOffset U) : Choice → ℝ
  | (i, true) => qfbAdjointForwardRate U i a
  | (i, false) => qfbAdjointBackwardRate U i a

/-- Adjoint rates are nonnegative because they are original outgoing rates at
the corresponding forward predecessor state. -/
theorem qfbAdjointRate_nonneg (U : Rect) (a : Environment × GridOffset U)
    (c : Choice) : 0 ≤ qfbAdjointRate U a c := by
  rcases c with ⟨i, b⟩
  cases b
  · exact currentForwardRate_nonneg _ _ _
  · exact currentBackwardRate_nonneg _ _ _

/-- Every adjoint outgoing rate is at most one. -/
theorem qfbAdjointRate_le_one (U : Rect) (a : Environment × GridOffset U)
    (c : Choice) : qfbAdjointRate U a c ≤ 1 := by
  rcases c with ⟨i, b⟩
  cases b
  · exact currentRate_le_one _ _ (i, true)
  · exact currentRate_le_one _ _ (i, false)

/-- The ice rule makes the total adjoint outgoing rate two, with no symmetry
or ellipticity premise. -/
theorem qfbAdjointRate_sum (U : Rect) (a : Environment × GridOffset U) :
    ∑ c : Choice, qfbAdjointRate U a c = 2 := by
  have hf (i : Axis) := qfb_forwardRate_add_adjointForwardRate U i a
  have hb (i : Axis) := qfb_backwardRate_add_adjointBackwardRate U i a
  have htotal := currentRate_sum a.1 0
  rw [Fintype.sum_prod_type] at htotal ⊢
  simp only [Fintype.sum_bool, currentRate] at htotal
  simp only [Fintype.sum_bool, qfbAdjointRate]
  calc
    (∑ i : Axis, (qfbAdjointForwardRate U i a + qfbAdjointBackwardRate U i a)) =
        ∑ i : Axis, (2 - (currentForwardRate a.1 0 i +
          currentBackwardRate a.1 0 i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      have hfi := hf i
      have hbi := hb i
      linarith
    _ = 4 - ∑ i : Axis, (currentForwardRate a.1 0 i +
          currentBackwardRate a.1 0 i) := by simp; norm_num
    _ = 2 := by rw [htotal]; norm_num

/-- Division of the adjoint rates by their total rate gives total mass one. -/
theorem qfbAdjointRate_half_sum (U : Rect) (a : Environment × GridOffset U) :
    ∑ c : Choice, qfbAdjointRate U a c / 2 = 1 := by
  rw [← Finset.sum_div, qfbAdjointRate_sum]
  norm_num

/-- Ungrouped adjoint probability weights. -/
def qfbAdjointChoiceWeight (U : Rect) (a : Environment × GridOffset U)
    (c : Choice) : ℝ≥0∞ := ENNReal.ofReal (qfbAdjointRate U a c / 2)

/-- The adjoint weights form a probability mass function. -/
theorem qfbAdjointChoiceWeight_sum (U : Rect) (a : Environment × GridOffset U) :
    ∑ c : Choice, qfbAdjointChoiceWeight U a c = 1 := by
  unfold qfbAdjointChoiceWeight
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun c _ => div_nonneg (qfbAdjointRate_nonneg U a c) (by norm_num)),
    qfbAdjointRate_half_sum]
  exact ENNReal.ofReal_one

/-- The adjoint outgoing-choice law on the unchanged augmented state. -/
noncomputable def qfbAdjointChoicePMF (U : Rect)
    (a : Environment × GridOffset U) : PMF Choice :=
  PMF.ofFintype (qfbAdjointChoiceWeight U a) (qfbAdjointChoiceWeight_sum U a)

@[simp] theorem qfbAdjointChoicePMF_apply (U : Rect)
    (a : Environment × GridOffset U) (c : Choice) :
    qfbAdjointChoicePMF U a c = ENNReal.ofReal (qfbAdjointRate U a c / 2) := rfl

/-- The adjoint one-choice mean is the backward compensator divided by the
total outgoing rate two. -/
theorem integral_qfbSignedJump_adjoint (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    (∫ c, qfbSignedJump V a c ∂(qfbAdjointChoicePMF U a).toMeasure) =
      qfbBackwardCompensator U V a / 2 := by
  rw [PMF.integral_eq_sum]
  have hterm (c : Choice) :
      ((qfbAdjointChoicePMF U a c).toReal) • qfbSignedJump V a c =
        (qfbAdjointRate U a c / 2) * qfbSignedJump V a c := by
    rw [qfbAdjointChoicePMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (qfbAdjointRate_nonneg U a c) (by norm_num)), smul_eq_mul]
  simp_rw [hterm]
  unfold qfbBackwardCompensator
  rw [Fintype.sum_prod_type, Finset.sum_div]
  simp only [Fintype.sum_bool, qfbSignedJump, qfbAdjointRate, Fin.sum_univ_two]
  ring

/-- The adjoint one-choice second moment is exactly half the literal backward
bracket density, before subtracting the discrete compensator mean. -/
theorem integral_qfbSignedJump_sq_adjoint (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    (∫ c, (qfbSignedJump V a c) ^ 2 ∂(qfbAdjointChoicePMF U a).toMeasure) =
      qfbBackwardBracketDensity U V a / 2 := by
  rw [PMF.integral_eq_sum]
  have hterm (c : Choice) :
      ((qfbAdjointChoicePMF U a c).toReal) • (qfbSignedJump V a c) ^ 2 =
        (qfbAdjointRate U a c / 2) * (qfbSignedJump V a c) ^ 2 := by
    rw [qfbAdjointChoicePMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (qfbAdjointRate_nonneg U a c) (by norm_num)), smul_eq_mul]
  simp_rw [hterm]
  unfold qfbBackwardBracketDensity
  rw [Fintype.sum_prod_type, Finset.sum_div]
  simp only [Fintype.sum_bool, qfbSignedJump, qfbAdjointRate, Fin.sum_univ_two]
  ring

/-- Flip the direction of an outgoing choice while retaining its axis. -/
def qfbFlipChoice (c : Choice) : Choice := (c.1, !c.2)

@[simp] theorem spatialJump_qfbFlipChoice (c : Choice) :
    spatialJump (qfbFlipChoice c) = -spatialJump c := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [qfbFlipChoice, spatialJump]

/-- Reverse and flip a fixed length-`N` choice prefix. Values outside that
prefix are inert and are never used by the reversal identities. -/
def qfbReverseChoices (N : ℕ) (C : ℕ → Choice) : ℕ → Choice :=
  fun k => if k < N then qfbFlipChoice (C (N - 1 - k)) else (0, false)

/-- The reversed path, started at the original terminal position, retraces the
original path at `(T-t)` on the completed-jump time grid. -/
theorem walkState_qfbReverseChoices (start : Lattice) (C : ℕ → Choice)
    (N : ℕ) : ∀ {k : ℕ}, k ≤ N →
      walkState (walkState start C N) (qfbReverseChoices N C) k =
        walkState start C (N - k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
      have hlt : k < N := Nat.lt_of_succ_le hk
      rw [walkState_succ, ih hk']
      have hindex : N - k = (N - 1 - k) + 1 := by omega
      rw [hindex, walkState_succ]
      simp only [qfbReverseChoices, hlt, ↓reduceIte, spatialJump_qfbFlipChoice]
      have hsub : N - (k + 1) = N - 1 - k := by omega
      rw [hsub]
      abel

/-- Reversing the augmented state preserves the original environment and grid
offset at every point of the completed finite prefix. The translation is by
the displacement from the terminal point, not by its absolute position. -/
theorem jointTranslate_qfbReverseChoices (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {N k : ℕ} (hk : k ≤ N) :
    jointTranslate U
        (walkState (walkState start C N) (qfbReverseChoices N C) k -
          walkState start C N)
        (tiledSkeletonState U a start C N) =
      tiledSkeletonState U a start C (N - k) := by
  rw [walkState_qfbReverseChoices start C N hk]
  unfold tiledSkeletonState
  rw [← jointTranslate_add]
  congr 1
  abel

/-- Reversing and flipping an outgoing choice at the original successor state
negates its qfb signed current value. -/
theorem qfbSignedJump_flip_at_forwardSucc (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (c : Choice) :
    qfbSignedJump V (jointTranslate U (spatialJump c) a) (qfbFlipChoice c) =
      -qfbSignedJump V a c := by
  rcases c with ⟨i, b⟩
  cases b <;>
    simp [qfbSignedJump, qfbFlipChoice, spatialJump, qfbCurrentTranslate,
      ← jointTranslate_add]

/-- A path started at zero records exactly the displacement of the reversed
path from the original terminal position. -/
theorem walkState_qfbReverseChoices_zero (start : Lattice) (C : ℕ → Choice)
    (N k : ℕ) :
    walkState 0 (qfbReverseChoices N C) k =
      walkState (walkState start C N) (qfbReverseChoices N C) k -
        walkState start C N := by
  let R := qfbReverseChoices N C
  let terminal := walkState start C N
  have hdis : displacement terminal R k = displacement 0 R k := by
    rw [displacement_eq_sum, displacement_eq_sum]
  have ht := walkState_eq_start_add_displacement terminal R k
  have hz := walkState_eq_start_add_displacement 0 R k
  rw [hdis] at ht
  rw [hz, ht]
  abel

/-- With relative initial position zero, the reversed augmented state is the
original state at `N-k`, including the unchanged offset. -/
theorem tiledSkeletonState_qfbReverseChoices_zero (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {N k : ℕ} (hk : k ≤ N) :
    tiledSkeletonState U (tiledSkeletonState U a start C N) 0
        (qfbReverseChoices N C) k = tiledSkeletonState U a start C (N - k) := by
  unfold tiledSkeletonState
  rw [walkState_qfbReverseChoices_zero]
  exact jointTranslate_qfbReverseChoices U a start C hk

/-- The full reversed signed jump sum is the negative of the original sum on
the same completed finite prefix. -/
theorem qfbSignedJumpSum_qfbReverseChoices (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    qfbSignedJumpSum U V (tiledSkeletonState U a start C N) 0 N
        (qfbReverseChoices N C) = -qfbSignedJumpSum U V a start N C := by
  unfold qfbSignedJumpSum
  calc
    (∑ k ∈ Finset.range N,
      qfbSignedJump V (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
        (qfbReverseChoices N C) k) ((qfbReverseChoices N C) k)) =
        ∑ k ∈ Finset.range N, -qfbSignedJump V
          (tiledSkeletonState U a start C (N - 1 - k)) (C (N - 1 - k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      have hkle : k ≤ N := Nat.le_of_lt hklt
      rw [tiledSkeletonState_qfbReverseChoices_zero U a start C hkle]
      simp only [qfbReverseChoices, hklt, ↓reduceIte]
      have hindex : N - k = (N - 1 - k) + 1 := by omega
      have hstate : tiledSkeletonState U a start C (N - k) =
          jointTranslate U (spatialJump (C (N - 1 - k)))
            (tiledSkeletonState U a start C (N - 1 - k)) := by
        unfold tiledSkeletonState
        rw [hindex, walkState_succ, ← jointTranslate_add]
        congr 1
        abel
      rw [hstate, qfbSignedJump_flip_at_forwardSucc]
    _ = -(∑ k ∈ Finset.range N, qfbSignedJump V
          (tiledSkeletonState U a start C (N - 1 - k)) (C (N - 1 - k))) := by
      rw [Finset.sum_neg_distrib]
    _ = -∑ k ∈ Finset.range N,
        qfbSignedJump V (tiledSkeletonState U a start C k) (C k) := by
      congr 1
      exact Finset.sum_range_reflect
        (fun k => qfbSignedJump V (tiledSkeletonState U a start C k) (C k)) N

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
