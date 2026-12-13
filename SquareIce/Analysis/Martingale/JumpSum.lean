import SquareIce.Analysis.Martingale.CommonBracket
import SquareIce.Analysis.Martingale.CommonStationary

/-! # Corrected jumps in the proof of Theorem 1.1

We evaluate each forward gradient at the initial endpoint of its
positive edge, including when the walk traverses that edge backwards.
We identify the two rate sums and telescope the jumps along each path.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (F : Axis → CommonEnvironment U → ℝ)

/-- The signed increment along the chosen oriented edge. -/
def commonSignedJump (a : CommonEnvironment U) (c : Choice) : ℝ :=
  if c.2 then F c.1 a else -F c.1 (commonTranslate U (-step c.1) a)

/-- The sum of the jumps up to and including time $t$. -/
def commonJumpSum (a : CommonEnvironment U) (start : Lattice) (t : ℝ)
    (z : QuenchedSpace) : ℝ :=
  ∑ k ∈ Finset.range ((realizedJumpClock z.1).count t),
    commonSignedJump U F (commonTranslate U (walkState start z.2 k) a) (z.2 k)

/-- The drift per unit time of the signed increments. -/
def commonJumpDrift (a : CommonEnvironment U) : ℝ :=
  ∑ c : Choice, currentRate a.1.1 0 c * commonSignedJump U F a c

/-- The sum of signed increments compensated by its integrated drift. -/
def commonCompensatedSum (a : CommonEnvironment U) (start : Lattice) (t : ℝ)
    (z : QuenchedSpace) : ℝ :=
  commonJumpSum U F a start t z - commonOccupation U (commonJumpDrift U F) a start t z

variable (n : ℕ) (R : ℝ) (P : Datum2)

/-- The rate-weighted sum of squared jumps is exactly the density of
the bracket in Lemma 6.14. -/
theorem commonSignedJump_sq_sum (a : CommonEnvironment U) :
    ∑ c : Choice, currentRate a.1.1 0 c * commonSignedJump U (commonGradient U n R P) a c ^ 2 =
      commonBracketDensity U n R P a := by
  rw [Fintype.sum_prod_type]
  simp [currentRate, commonSignedJump, commonBracketDensity, add_comm]

theorem commonJumpDrift_eq (a : CommonEnvironment U) :
    commonJumpDrift U (commonGradient U n R P) a =
      ∑ i : Axis, (WithLp.fst P).ofLp i * commonDrift U i a +
        commonGenerator U (commonPotential U n R P) a := by
  rw [commonJumpDrift, Fintype.sum_prod_type, commonGenerator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, currentRate, commonSignedJump, Bool.false_eq_true,
    ↓reduceIte, currentForwardRate, currentBackwardRate, zero_sub, commonGradient_eq_potential,
    ← commonTranslate_add, add_neg_cancel, commonTranslate_zero, commonDrift]
  ring

/-- For a single jump we recover the displacement in the direction
of the datum and the change of potential. -/
theorem commonSignedJump_eq (a : CommonEnvironment U) (c : Choice) :
    commonSignedJump U (commonGradient U n R P) a c =
      (WithLp.fst P).ofLp 0 * (spatialJump c).1 + (WithLp.fst P).ofLp 1 * (spatialJump c).2 +
        (commonPotential U n R P (commonTranslate U (spatialJump c) a) -
          commonPotential U n R P a) := by
  rcases c with ⟨i,b⟩
  cases b <;> simp only [spatialJump, commonSignedJump, Bool.false_eq_true, ↓reduceIte,
    commonGradient_eq_potential, ← commonTranslate_add, add_neg_cancel, commonTranslate_zero]
  all_goals fin_cases i <;> norm_num [step] <;> ring

theorem commonJumpSum_eq (a : CommonEnvironment U) (start : Lattice) (t : ℝ)
    (z : QuenchedSpace) :
    commonJumpSum U (commonGradient U n R P) a start t z =
      let x := displacement start z.2 ((realizedJumpClock z.1).count t)
      (WithLp.fst P).ofLp 0 * x.1 + (WithLp.fst P).ofLp 1 * x.2 +
        commonPotential U n R P (commonTimeState U start t (a,z)) -
          commonPotential U n R P (commonTranslate U start a) := by
  unfold commonJumpSum commonTimeState
  generalize (realizedJumpClock z.1).count t = N
  induction N with
  | zero => simp [displacement_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, commonSignedJump_eq, displacement_succ, walkState_succ,
      add_comm (walkState start z.2 k), commonTranslate_add]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- Identity (qmart), pathwise for every direction and every time. -/
theorem common_qmart (a : CommonEnvironment U) (t : ℝ) (z : QuenchedSpace) :
    commonCompensatedSum U (commonGradient U n R P) a 0 t z =
      let x := walkState 0 z.2 ((realizedJumpClock z.1).count t)
      (WithLp.fst P).ofLp 0 * x.1 + (WithLp.fst P).ofLp 1 * x.2 +
        commonPotential U n R P (commonTimeState U 0 t (a,z)) - commonPotential U n R P a -
        commonOccupation U (fun b => ∑ i : Axis, (WithLp.fst P).ofLp i * commonDrift U i b +
          commonGenerator U (commonPotential U n R P) b) a 0 t z := by
  rw [commonCompensatedSum, commonJumpSum_eq, commonTranslate_zero,
    funext (commonJumpDrift_eq U n R P)]
  simp only [displacement, sub_zero]

end
end SquareIce.FiniteCell.ShortInterval
