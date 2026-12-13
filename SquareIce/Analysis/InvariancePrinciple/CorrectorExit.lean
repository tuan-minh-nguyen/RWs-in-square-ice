import SquareIce.Analysis.Martingale.JumpFourth
import SquareIce.Probability.Stopping.RawWalkFirstExit

/-! # Removal of the corrector before the first spatial exit

We compare the vector walk and its compensated sum up to the first
exit. We keep the extra unit of distance at the last jump.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

open MeasureTheory Set
open scoped NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (n : ℕ) (R s : ℝ)

/-- The two coordinate potentials, evaluated at the same offset. -/
def commonVectorPotential (a : CommonEnvironment U) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (commonPotential U n R (jumpDatum s 0) a,
    commonPotential U n R (jumpDatum s 1) a)

/-- The two integrated compensators at physical time $t$. -/
def commonVectorDrift (a : CommonEnvironment U) (t : ℝ) (z : QuenchedSpace) :
    WithLp 2 (ℝ × ℝ) :=
  let d (i : Axis) := commonJumpDrift U (commonGradient U n R (jumpDatum s i))
  WithLp.toLp 2 (commonOccupation U (d 0) a 0 t z, commonOccupation U (d 1) a 0 t z)

/-- The compensated walk of (qmart). -/
def commonVectorCompensatedSum (a : CommonEnvironment U) (t : ℝ) (z : QuenchedSpace) :
    WithLp 2 (ℝ × ℝ) :=
  let M (i : Axis) := commonCompensatedSum U (commonGradient U n R (jumpDatum s i)) a 0 t z
  WithLp.toLp 2 (M 0, M 1)

/-- The unscaled walk on the realized clock, started at the origin. -/
def commonWalkPosition (t : ℝ) (z : QuenchedSpace) : Lattice :=
  walkState 0 z.2 ((realizedJumpClock z.1).count t)

theorem commonVector_qmart (a : CommonEnvironment U) (t : ℝ) (z : QuenchedSpace) :
    commonVectorCompensatedSum U n R s a t z =
      euclideanEmbed (commonWalkPosition t z) +
        (commonVectorPotential U n R s (commonTimeState U 0 t (a,z)) -
          commonVectorPotential U n R s a) - commonVectorDrift U n R s a t z := by
  rw [WithLp.ext_iff]
  apply Prod.ext <;>
    simp [commonVectorCompensatedSum, commonCompensatedSum, commonJumpSum_eq,
      commonWalkPosition, displacement, commonVectorPotential,
      commonVectorDrift, euclideanEmbed, jumpDatum] <;> ring

private theorem exit_point {ρ : ℝ} (hρ : 0 < ρ) {H : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ realizedRawExitEvent ρ 0 H) :
    ∃ t ∈ Icc (0:ℝ) H, ρ ≤ ‖euclideanEmbed (commonWalkPosition t z)‖ ∧
      ‖euclideanEmbed (commonWalkPosition t z)‖ < ρ + 1 := by
  obtain ⟨k,hk,hk'⟩ := hz
  have h := norm_rawDisplacement_firstExit_lt_add_one hρ hk
  simp only [displacement, sub_zero] at h
  cases k with
  | zero => simp [euclideanEmbed_zero, not_le.mpr hρ] at h
  | succ k =>
    let c := realizedJumpClock z.1
    refine ⟨c.jumpTime k, ⟨(c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le k))).le,
      c.jumpTime_le_of_lt_count (show k < c.count H from hk')⟩, ?_⟩
    simp only [commonWalkPosition, c, JumpClock.count_jumpTime]
    exact h

variable (a : CommonEnvironment U) {L b ε : ℝ} (hL : 0 < L) (hb : 1 ≤ b) (hε : 0 < ε)
    (hmax : ∀ y : Lattice, ‖euclideanEmbed y‖ ≤ (L+1)*b →
      ∀ i : Axis, |commonPotential U n R (jumpDatum s i) (commonTranslate U y a)| ≤ ε/8*b)

include hL hb hε hmax

private theorem error_before_exit (t : ℝ) (z : QuenchedSpace)
    (hy : ‖euclideanEmbed (commonWalkPosition t z)‖ ≤ (L+1)*b)
    (hd : ‖commonVectorDrift U n R s a t z‖ ≤ ε/2*b) :
    ‖euclideanEmbed (commonWalkPosition t z) - commonVectorCompensatedSum U n R s a t z‖ ≤ ε*b := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hu (y : Lattice) (h : ‖euclideanEmbed y‖ ≤ (L+1)*b) :
      ‖commonVectorPotential U n R s (commonTranslate U y a)‖ ≤ ε/4*b := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hmax y h 0) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hmax y h 1) 2)).trans ?_
    nlinarith only [sq_nonneg (ε*b)]
  have h₀ := hu 0 (by rw [euclideanEmbed_zero, norm_zero]; positivity)
  rw [commonTranslate_zero] at h₀
  rw [commonVector_qmart, sub_sub_eq_add_sub, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans (add_le_add hd ((norm_sub_le _ _).trans
    (add_le_add (hu _ hy) h₀)) |>.trans ?_)
  exact le_of_eq (by ring)

/-- If the walk exits, the compensated sum or the integrated drift must
reach the corresponding threshold by the same time. -/
theorem common_exit_subset (H : ℝ≥0) :
    realizedRawExitEvent (L*b) 0 H ⊆
      {z | ∃ t ∈ Icc (0:ℝ) H, (L-ε)*b ≤ ‖commonVectorCompensatedSum U n R s a t z‖} ∪
      {z | ∃ t ∈ Icc (0:ℝ) H, ε/2*b < ‖commonVectorDrift U n R s a t z‖} := by
  intro z hz
  obtain ⟨t,ht,h₁,h₂⟩ := exit_point (mul_pos hL (zero_lt_one.trans_le hb)) hz
  rcases le_or_gt ‖commonVectorDrift U n R s a t z‖ (ε/2*b) with hd | hd
  · left
    refine ⟨t, ht, ?_⟩
    have he := error_before_exit U n R s a hL hb hε hmax t z (by linarith only [h₂, hb]) hd
    have hh := (norm_sub_norm_le _ _).trans he
    linarith only [h₁,hh]
  · exact Or.inr ⟨t,ht,hd⟩

/-- We can compare the uncorrected and compensated paths uniformly
without separately estimating the exit probability. -/
theorem common_walk_comparison (H : ℝ≥0) (μ : Measure QuenchedSpace) [IsFiniteMeasure μ] :
    μ.real {z | ∃ t ∈ Icc (0:ℝ) H, ε*b <
      ‖euclideanEmbed (commonWalkPosition t z) - commonVectorCompensatedSum U n R s a t z‖} ≤
      μ.real {z | ∃ t ∈ Icc (0:ℝ) H, (L-ε)*b ≤ ‖commonVectorCompensatedSum U n R s a t z‖} +
      μ.real {z | ∃ t ∈ Icc (0:ℝ) H, ε/2*b < ‖commonVectorDrift U n R s a t z‖} := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  rintro z ⟨t,ht,hbad⟩
  rcases le_or_gt (L*b) ‖euclideanEmbed (commonWalkPosition t z)‖ with hy | hy
  · apply common_exit_subset U n R s a hL hb hε hmax H
    apply (mem_realizedRawExitEvent_iff _ _ _ _).mpr
    exact ⟨_, (realizedJumpClock z.1).monotone_count ht.2, by simpa [displacement,
      commonWalkPosition] using hy⟩
  · right
    refine ⟨t,ht,lt_of_not_ge fun hd => ?_⟩
    exact (not_lt.mpr (error_before_exit U n R s a hL hb hε hmax t z
      (by linarith only [hy,hb]) hd)) hbad

end
end SquareIce.FiniteCell.ShortInterval
